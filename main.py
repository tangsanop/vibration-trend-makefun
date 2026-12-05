"""Classify vibration trends after normalizing recurring operating modes.
The legacy detector and model-fitting pass compare evidence across five labels.
Those labels cover no change, insufficient data, rise, stable step, and recovery.
Robust summaries help distinguish persistent changes from cycles and noise.
Accepted onset times receive local refinement against nearby observations.
"""
import os,json,math,statistics,bisect
from pathlib import Path
M=statistics.median
def legacy(t,v):
 n=len(v);s=sorted(v);cut=0
 # A disconnected low-amplitude population is inactivity, except an internal pulse.
 gaps=[(s[i+1]/s[i],i) for i in range(n-1) if s[i]>0 and s[i+1]/s[i]>1.5 and i>=2 and n-i-2>=3]
 _,k=max(gaps,default=(1,0));r=M(s[k+1:])/M(s[:k+1]) if gaps else 1
 if r>=7:
  h=[i for i,x in enumerate(v) if x>s[k]]
  internal=h and h[0]>0 and h[-1]<n-1 and h[-1]-h[0]+1==len(h) and t[h[-1]]-t[h[0]]<(t[-1]-t[0])*.5
  first=next((i for i,x in enumerate(v) if x>s[k]),n)
  returned=any(x<=s[k] and t[i]>t[first]+14 for i,x in enumerate(v[first+1:],first+1))
  if not internal and (r>=13 or returned):cut=(s[k]*s[k+1])**.5
 a=[(x,math.log(y)) for x,y in zip(t,v) if y>cut]
 if len(a)<15 or a[-1][0]-a[0][0]<14:return 'insufficient_data',None
 clock=[x for x,y in a];cadence=M([clock[k+1]-clock[k] for k in range(len(clock)-1)])
 raw=a
 # Isolated excursions are removed without shortening the evidence clock.
 clean=[]
 for i,(x,y) in enumerate(a):
  if not (i>0 and abs(y-a[i-1][1])<=1 or i>1 and abs(y-a[i-2][1])<=1 or i+1<len(a) and abs(y-a[i+1][1])<=1 or i+2<len(a) and abs(y-a[i+2][1])<=1):continue
  clean.append((x,y))
 if len(clean)<2:return 'no_change',None
 bins={}
 for x,y in clean:bins.setdefault(int(x),[]).append((x,y))
 a=[]
 for group in bins.values():
  a.extend(group if len(group)<=8 else [group[round(j*(len(group)-1)/7)] for j in range(8)])
 # Remove recurring discrete operating offsets, only after an observed return.
 early=[y for x,y in a if x<a[0][0]+max(40,(a[-1][0]-a[0][0])*.32)]
 def cluster(values):
  c=[]
  for y in sorted(values):
   if not c or y-c[-1][-1]>.075:c.append([])
   c[-1].append(y)
  return [M(z) for z in c if len(z)>=3]
 levels=cluster(early)
 if 1<len(levels)<5 and min(v-u for u,v in zip(levels,levels[1:]))>.2:
  edges=[(u+v)/2 for u,v in zip(levels,levels[1:])]
  states=[bisect.bisect_right(edges,y) for y in early]
  runs=[z for i,z in enumerate(states) if not i or z!=states[i-1]]
  if all(runs.count(j)>=2 for j in range(len(levels))):
   offsets=[z-levels[0] for z in levels];centers=cluster([y for x,y in a]);mapping={}
   for c in centers:
    if c in mapping:continue
    targets=[min(centers,key=lambda z:abs(z-c-o)) for o in offsets]
    if max(abs(z-c-o) for z,o in zip(targets,offsets))<.06:
     for z,o in zip(targets,offsets):mapping[z]=o
   edges=[(u+v)/2 for u,v in zip(centers,centers[1:])]
   a=[(x,y-mapping.get(centers[bisect.bisect_right(edges,y)],0)) for x,y in a]
 # Equal weighting per elapsed day.
 bins={}
 for x,y in a:bins.setdefault(int(x),[]).append((x,y))
 b=[(M([x for x,y in z]),M([y for x,y in z])) for z in bins.values()]
 bt=[x for x,y in b];by=[y for x,y in b]
 pre=[y for x,y in b if x<=b[0][0]+12]
 base=M(pre);noise=M([abs(y-base) for y in pre]);threshold=max(.012,noise*1.5)
 # Reject recurrent weekly peaks and a tail return to a previously seen regime.
 peaks=[i for i in range(1,len(by)-1) if by[i]>base+max(.04,noise*1.5) and by[i]>=by[i-1] and by[i]>by[i+1]]
 if len(peaks)>=4 and bt[peaks[-1]]-bt[peaks[0]]>=21 and abs(by[-1]-base)<.2:
  spacing=M([bt[y]-bt[x] for x,y in zip(peaks,peaks[1:])])
  if 4<=spacing<=10:return 'no_change',None
 runs=[];run=[];start=0;end=0
 for x,y in b:
  if y>base+.2:
   if not run:start=x
   run.append(y);end=x
  elif run:runs.append((start,end,run));run=[]
 if run:runs.append((start,end,run))
 tail=by[-5:]
 if len(runs)>1 and len(runs[-1][2])>=5 and by[-1]>base+max(.12,noise*2.5) and any(len(z)>=5 and runs[-1][0]-e>=14 and abs(M(z)-M(tail))<.06 for s0,e,z in runs[:-1]):return 'no_change',None
 # Smooth cycles, but preserve abrupt short multi-day pulses.
 smooth=[]
 for i,x in enumerate(bt):
  l=bisect.bisect_left(bt,x-3);r=bisect.bisect_right(bt,x+3)
  smooth.append(sum(by[l:r])/(r-l))
 candidates=[];at=[x for x,y in a];scale=max(v)/min(v)
 globalheight=max(smooth)-base
 threshold=max(threshold,min(.3,globalheight*.15) if noise>.02 else 0)
 if len(b)<50 and max(v)/min(v)<=7 and noise>.1 and len(b)>=3 and b[-1][0]-b[-3][0]<7 and M(by[-3:])>base+max(.3,noise*1.5):return 'insufficient_data',None
 rawhigh=[(x,y) for x,y in raw if x>=b[0][0]+14 and y>base+max(.5,noise*3)]
 if len(rawhigh)==2 and 1.5<=rawhigh[1][0]-rawhigh[0][0]<=3 and abs(rawhigh[1][1]-rawhigh[0][1])<.2 and clock[-1]-rawhigh[1][0]>=14 and abs(M([z for xx,z in b if xx>=clock[-1]-7])-base)<max(.12,noise*2):return 'spike_recovery',rawhigh[0][0]
 for i in range(1,len(a)):
  x,y=a[i];prev=a[i-1][0]
  if i<6 or prev-a[0][0]<10:continue
  if candidates and x-a[candidates[-1]][0]<7:continue
  j=bisect.bisect_left(bt,x);j=min(j,len(b)-1)
  if y>base+max(threshold,noise*8 if noise>.15 and scale>7 else 0) and smooth[j]>base+threshold:
   # Search a locally sustained departure, not one isolated noisy reading.
   post=[z for xx,z in a[i:max(i+2,bisect.bisect_right(at,x+7))]]
   if len(post)>=2 and (M(post)>base+threshold or a[i+1][0]-x>=1 and a[i+1][1]>base+threshold):
    candidates.append(i)
 restart_until=-1
 for i in candidates:
  x,y=a[i]
  if x<restart_until:continue
  onset=x
  # Returns after an inactive gap are transients if they immediately decay.
  originalprev=clock[max(0,bisect.bisect_left(clock,x)-1)]
  near=[(xx,z) for xx,z in a[i:] if xx<=x+7]
  inactive=x-originalprev>max(4,3*cadence)
  later=[z for xx,z in a[i:] if x+7<=xx<=x+14]
  if inactive and len(near)>1 and near[-1][1]<y-.15 and (not later or M(later)<=base+max(.12,threshold)):
   restart_until=x+14;continue
  postlen=len(a)-i;shape=a
  for count in range(5,1,-1):
   if len(a)>count+7 and clock[-1]-(a[-count-1][0]+a[-count][0])/2<7:
    prior=[z for xx,z in a[max(i,len(a)-count-20):-count]]
    if prior and max(prior)-min(prior)<max(.08,noise*3) and min(z for xx,z in a[-count:])>M(prior)+.2:
     shape=a[:-count];break
  end=M([z for xx,z in shape if xx>=shape[-1][0]-max(5,min(14,(shape[-1][0]-x)*.2))])
  sb=[z for xx,z in b if x<=xx<=shape[-1][0]];peak=max(sb or [y]);height=peak-base
  before=[z for xx,z in a[:i]]
  if y<=max(before)+.03 and end<=max(before)+.03 and noise>.1:continue
  if 2<=postlen<=5 and clock[-1]-(originalprev+x)/2<7:
   if min(z for xx,z in a[i:])>max(before)+.05:return 'insufficient_data',None
  if postlen<7 or clock[-1]-x<14:continue
  if height<max(.12,noise*2.5):continue
  # Refine a gradual onset by fitting the initial departure to several powers.
  if (y-base<max(.12,noise*1.8) or a[i-1][1]>base+threshold*.5) and noise<.08:
   region=[(xx,z) for xx,z in b if x-12<=xx<=x+18]
   best=(1e100,onset)
   for o in [x-12+k*.5 for k in range(29)]:
    if o<a[0][0]+10:continue
    for power in [.5,1,2]:
     q=[max(0,xx-o)**power for xx,z in region];den=sum(z*z for z in q)
     slope=sum(z*(yy-base) for z,(xx,yy) in zip(q,region))/max(den,1e-20)
     err=sum(min((yy-base-slope*z)**2,.25) for z,(xx,yy) in zip(q,region))
     if err<best[0]:best=(err,o)
   onset=best[1]+(.5 if noise>.02 else 0)
  peak_times=[xx for xx,z in b if x<=xx<=shape[-1][0] and z>base+height*.75]
  recoverybase=M([z for xx,z in b if xx<x])
  if end-recoverybase<height*.5 and (end-recoverybase<.3 or peak_times and peak_times[-1]-peak_times[0]>7):
   if height<max(.12,noise*5):continue
   return 'spike_recovery',onset
  endtime=shape[-1][0]
  tail1=[z for xx,z in b if endtime-7<xx<=endtime]
  tail0=[z for xx,z in b if endtime-14<xx<=endtime-7]
  region=[(xx,z) for xx,z in b if xx>=max(x,bt[-1]-30) and xx<=shape[-1][0]]
  mx=M([xx for xx,z in region]);my=M([z for xx,z in region]);den=sum((xx-mx)**2 for xx,z in region)
  slope=sum((xx-mx)*(z-my) for xx,z in region)/max(den,1e-12)
  rising=bool(tail0 and tail1 and M(tail1)-M(tail0)>max(.02,noise*.65) or slope>.009 and region[-1][1]-region[0][1]>.2)
  if len(shape)>2 and max(z for xx,z in shape[-2:])-min(z for xx,z in shape[-2:])<1e-8:rising=False
  return ('sustained_rise' if rising else 'step_stable'),onset
 return 'no_change',None
def prepare(t,v):
 s=sorted(v);g=[(math.log(s[i+1]/s[i]),i) for i in range(2,len(s)-3) if s[i]>0]
 gap,k=max(g,default=(0,0));cut=0
 if gap>.65 and M(s[k+1:])/M(s[:k+1])>10:
  h=[i for i,y in enumerate(v) if y>s[k]]
  if not(h[0]>0 and h[-1]<len(v)-1 and h[-1]-h[0]+1==len(h)):cut=s[k]
 a=[(x,math.log(y)) for x,y in zip(t,v) if y>cut]
 if len(a)<15 or a[-1][0]-a[0][0]<14:return a,0
 # Preserve at most one point per day (median) after removing isolated large glitches.
 a=[(x,y) for i,(x,y) in enumerate(a) if min([abs(y-a[j][1]) for j in range(max(0,i-2),min(len(a),i+3)) if j!=i] or [0])<1.4]
 # Remove restart decays after extended inactive intervals.
 baseline=M([y for x,y in a]);z=[];until=-1
 for i,(x,y) in enumerate(a):
  if i and x-a[i-1][0]>5:
   near=[yy for xx,yy in a[i:i+4] if xx<=x+8]
   if len(near)>=2 and near[-1]<y-.2 and y>baseline+.2:until=x+8
   elif len(near)>=3 and near[0]<baseline+.15 and near[1]>baseline+.3 and near[-1]<near[1]-.2:
    later=[z for xx,z in a[i:] if x+8<=xx<=x+18]
    if later and abs(M(later)-baseline)<.12:until=x+8
  if x>=until:z.append((x,y))
 a=z
 # Estimate separation in a baseline window as a second mode candidate.
 early=[y for x,y in a if x<a[0][0]+max(20,(a[-1][0]-a[0][0])*.25)]
 lo=min(early);hi=max(early)
 for _ in range(8):
  l=[y for y in early if y<=(lo+hi)/2];h=[y for y in early if y>(lo+hi)/2]
  if not l or not h:break
  lo=M(l);hi=M(h)
 en=M([min(abs(y-lo),abs(y-hi)) for y in early]);eg=hi-lo
 est=eg if eg>max(.3,5*en) and min(len(l),len(h))>=3 else 0
 # Infer repeated operating offsets from increments rather than amplitude clusters.
 ds=[a[i][1]-a[i-1][1] for i in range(1,len(a))]
 ad=sorted(abs(z) for z in ds);nd=M(ad)
 best=sum(min(z*z,.25) for z in ds);gap=0;states=[0]*len(a)
 for seed in [est]+[M(ad[int(len(ad)*f):]) for f in [.7,.85,.93]]:
  if seed<max(.3,nd*4):continue
  g=seed
  for _ in range(3):
   previous_gap=g
   c0=c1=0.;paths=[];penalty=max(.004,nd*nd*2)
   for delta in ds:
    stay=min(delta*delta,.25)
    up=min((delta-g)**2,.25)+penalty
    down=min((delta+g)**2,.25)+penalty
    p0=c1+down<c0+stay;p1=c1+stay<c0+up
    n0=c1+down if p0 else c0+stay
    c1=c1+stay if p1 else c0+up
    c0=n0;paths.append((int(p0),int(p1)))
   costs=[c0,c1]
   state=int(costs[1]<costs[0]);ss=[state]
   for row in reversed(paths):state=row[state];ss.append(state)
   ss=ss[::-1];steps=[y-x for x,y in zip(ss,ss[1:])]
   jumps=[d*z for d,z in zip(ds,steps) if z]
   if not jumps:break
   g=M(jumps)
   if est and abs(g-est)<.2:g=(g+est)/2
   if g==previous_gap:break
  if len(jumps)>=4 and .3<g<max(1.5,est*1.3) and g>nd*4 and min(costs)+.08<best:
   best=min(costs)+.08;gap=g;states=ss
 a=[(x,y-gap*state) for (x,y),state in zip(a,states)]
 bins={}
 for x,y in a:bins.setdefault(int(x),[]).append((x,y))
 a=[(M([x for x,y in z]),M([y for x,y in z])) for z in bins.values()]
 return a,gap

def fit(a):
 ts=[x for x,y in a];ys=[y for x,y in a];n=len(a);span=ts[-1]-ts[0]
 base=M(ys[:max(5,n//5)]);ys=[y-base for y in ys]
 noise=M([abs(y) for y in ys[:max(5,n//5)]])
 sy=sum(ys);syy=sum(y*y for y in ys);null=syy-sy*sy/n
 # Prefix moments evaluate each piecewise polynomial without scanning the record.
 zs=[(x-ts[0])/span for x in ts]
 sums=[[0.] for _ in range(8)]
 for z,y in zip(zs,ys):
  row=(1,z,z*z,z*z*z,z*z*z*z,y,z*y,z*z*y)
  for p,value in zip(sums,row):p.append(p[-1]+value)
 def segment(i,j,c0,c1=0.,c2=0.):
  if i>=j:return 0.,0.,0.
  m0,m1,m2,m3,m4,y0,y1,y2=[p[j]-p[i] for p in sums]
  return (c0*m0+c1*m1+c2*m2,
          c0*c0*m0+2*c0*c1*m1+(c1*c1+2*c0*c2)*m2+2*c1*c2*m3+c2*c2*m4,
          c0*y0+c1*y1+c2*y2)
 def combine(*parts):return tuple(sum(z) for z in zip(*parts))
 def score(stats,penalty):
  sq,sqq,sqy=stats
  amp=max(0,(sqy-sq*sy/n)/max(sqq-sq*sq/n,1e-20))
  b=(sy-amp*sq)/n
  return syy-b*sy-amp*sqy+penalty
 penalty=max(.12,noise*noise*20);pulsepen=max(.16,noise*noise*25)
 best=(null,'no_change',None,0)
 coarse=max(1,span/150)
 onsets=[ts[0]+10+i*coarse for i in range(int((span-24)/coarse))]
 for stage in range(2):
  if stage:
   if best[2] is None:break
   center=best[2]
   onsets=sorted(set([center-coarse+i*.5 for i in range(int(4*coarse)+1) if ts[0]+10<=center-coarse+i*.5<=ts[-1]-14]+[(x+y)/2 for x,y in zip(ts,ts[1:]) if abs((x+y)/2-center)<=coarse]))
  for onset in onsets:
   o=(onset-ts[0])/span;i=bisect.bisect_right(ts,onset)
   for duration in (0,3,8,20):
    if not duration:stats=segment(i,n,1)
    else:
     j=bisect.bisect_right(ts,onset+duration);d=duration/span
     stats=combine(segment(i,j,-o/d,1/d),segment(j,n,1))
    error=score(stats,penalty)
    if error<best[0]:best=(error,'step_stable',onset,duration)
   denom=1-o
   q=[math.sqrt((z-o)/denom) for z in zs[i:]]
   stats=(sum(q),segment(i,n,-o/denom,1/denom)[0],sum(z*y for z,y in zip(q,ys[i:])))
   error=score(stats,penalty)
   if error<best[0]:best=(error,'sustained_rise',onset,.5)
   for power in (1,2):
    stats=segment(i,n,-o/denom,1/denom) if power==1 else segment(i,n,o*o/denom**2,-2*o/denom**2,1/denom**2)
    error=score(stats,penalty)
    if error<best[0]:best=(error,'sustained_rise',onset,power)
   for duration in (8,12,18,24,30):
    d=duration/span;j=bisect.bisect_right(ts,onset+duration*.4);k=bisect.bisect_right(ts,onset+duration)
    up=segment(i,j,-o/(d*.4),1/(d*.4))
    for floor in (0,.15,.3):
     slope=-(1-floor)/(d*.6)
     stats=combine(up,segment(j,k,1-slope*(o+d*.4),slope),segment(k,n,floor))
     error=score(stats,pulsepen)
     if error<best[0]:best=(error,'spike_recovery',onset,duration)
 if best[1]=='spike_recovery':
  onset=best[2]
  baseline=M([y for x,y in a if x<onset])
  region=[(x,y) for x,y in a if onset<=x<=onset+best[3]]
  if region:
   height=max(y for x,y in region)-baseline
   support=[x for x,y in region if y>baseline+max(.12,noise*3,height*.4)]
   if len(support)<2 or support[-1]-support[0]<1:return 'no_change',None
 return best[1:3] if best[0]<null*.65 else ('no_change',None)

def classify(t,v):
 old=legacy(t,v)
 if old[0]=='insufficient_data':return old
 if old[0]=='no_change' and len(t)>=20:
  tail=v[-3:];prior=v[:-3]
  if t[-1]-(t[-4]+t[-3])/2<7 and min(tail)>max(prior)*1.2:return 'insufficient_data',None
 dt=[y-x for x,y in zip(t,t[1:])];cad=M(dt)
 if M([abs(x-cad) for x in dt])<=cad*.3:return old
 a,gap=prepare(t,v)
 if len(a)<=25:return old
 result=fit(a)
 pre=a[:max(5,len(a)//4)];mx=sum(x for x,y in pre)/len(pre);my=M([y for x,y in pre])
 drift=sum((x-mx)*(y-my) for x,y in pre)/max(1e-9,sum((x-mx)**2 for x,y in pre))
 if result[0]==old[0]=='sustained_rise':
  windows=[pre[i*len(pre)//3:(i+1)*len(pre)//3] for i in range(3)]
  centers=[(M([x for x,y in w]),M([y for x,y in w])) for w in windows]
  drift=M([(y2-y1)/max(1e-9,x2-x1) for i,(x1,y1) in enumerate(centers) for x2,y2 in centers[i+1:]])
 if result[1] is None:
  if old[1] is None or t[-1]-old[1]>=24:return result
  return old
 if a[-1][0]-result[1]<24 or drift>=.004:return old
 return result
for p in Path(os.getenv('MAKEFUN_INPUT_DIR','/input')).glob('*.in'):
 d=json.loads(p.read_text());label,onset=classify(d['timestamps'],d['values'])
 if onset is not None:onset=max(d['timestamps'][0],min(d['timestamps'][-1],onset))
 out=Path(os.getenv('MAKEFUN_OUTPUT_DIR','/output'));out.mkdir(parents=True,exist_ok=True)
 (out/(p.stem+'.out')).write_text(json.dumps(dict(label=label,onset_time=onset))+'\n')
