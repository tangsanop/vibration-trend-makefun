import heapq,json,os
from bisect import bisect_left as bl,bisect_right as br
from math import log,exp,log1p,sqrt
from functools import cache
NC,ID,SS,SR,SP='no_change','insufficient_data','step_stable','sustained_rise','spike_recovery'
L=len;S=sum;R=range;M=max;m=min;A=abs;B=sorted;Z=zip
def med(a):
	if not a:return 0.
	a=B(a);n=L(a);return a[n//2]if n%2 else(a[n//2-1]+a[n//2])/2
def mad(a):
	x=med(a);return med([A(v-x)for v in a])
def okw(t,y):
	i=bl(t,y);return i>=6 and t[i-1]-t[0]>=10 and L(t)-i>=7 and t[-1]-y>=14
def act(z,t):
	n=L(z)
	if n<8:return[True]*n
	e=B(z);r=e[n//2];k=n
	while k and z[k-1]<r-2.996:k-=1
	if n-k>=5 and k>=7:return[i<k for i in R(n)]
	g=[(e[i]-e[i-1],i)for i in R(1,n)if e[i]-e[i-1]>=1.099 or(e[i]-e[i-1]>=.4 and e[i-1]<-1.897 and e[i]<0)]
	for _,k in B(g,reverse=True)[:8]:
		if k<2 or n-k<1:continue
		lo,hi=e[k-1],e[k]
		if e[k+(n-k)//2]-e[k//2]<=1.099:continue
		H=[i for i,x in enumerate(z)if x>=hi]
		if L(H)<5:continue
		if L(H)<7 and not any(b==a+1 for a,b in Z(H,H[1:])):continue
		if H[0]>=6 and H[-1]<n-7 and A(med(z[:H[0]])-med(z[H[-1]+1:]))<.2:continue
		q=next((i for i in H if i+3<n and S(z[j]>=hi for j in R(i,m(n,i+5)))>=4),H[0])
		if q>=6 and S(x<=lo for x in z[:q])>=.9*k and t[q-1]-t[0]>=10 and L(H)>=7 and t[H[-1]]-t[q]>=14:
			if H[-1]>=n-2:continue
			P=[x for x in z[H[-1]+1:]if x<=lo]
			if L(P)>=7 and A(med(z[:q])-med(P))<.2:continue
		return[x>lo for x in z]
	return[True]*n
def dgl(t,z):
	n=L(z);kp=[True]*n;cd=[]
	for i in R(1,n-1):
		a,b=z[i]-z[i-1],z[i]-z[i+1]
		if a*b>0 and m(A(a),A(b))>.35:cd.append(i)
	if L(cd)>M(8,n//200):return list(R(n))
	for i in cd:
		nb=z[M(0,i-8):i]+z[i+1:i+9];x=med(nb)
		if A(z[i]-x)>M(.5,5*mad(nb)):
			if z[i]>x+.3 and(z[i-1]>x+.3 or z[i+1]>x+.3):continue
			kp[i]=False
	return[i for i in R(n)if kp[i]]
def bns(t,z,b=219):
	h=M(.05 if b<400 else 1e-12,(t[-1]-t[0])/b);tt=[];zz=[];g=0;j=0
	for f in R(1,L(t)+1):
		k=m(int((t[f]-t[0])/h),b-1)if f<L(t)else-1
		if k!=j:tt.append(med(t[g:f]));zz.append(med(z[g:f]));g=f;j=k
	if b<400 and L(zz)>4:zz=[med(zz[M(0,i-1):i+2])for i in R(L(zz))]
	return tt,zz,h
def shv(x,y,c,d):
	dx=M(0.,x-y)
	if c=='s':return float(x>=y)
	if c=='b':return log1p(d[1]*m(1.,dx/d[0]))
	if c=='g':return log1p(dx/d)
	return(dx/100)**d
def core(t,z,u):
	idx=list(R(L(t)))
	if L(idx)>90:idx=[i*(L(t)-1)//89 for i in R(90)]
	N=[t[i]for i in idx];O=[z[i]for i in idx];V=L(N)
	cd=B(set(t+[(t[i]+t[i+1])/2 for i in R(L(t)-1)if t[i+1]-t[i]>3]))
	if L(cd)>26:cd=[cd[i*(L(cd)-1)//25]for i in R(26)]
	cd=B(set(cd+[t[6],t[-7],t[0]+10,t[-1]-14]))
	sh=[('s',0)]+[('b',(a,b))for a in(5,10,20,40,60,80,90,120)for b in(1,2)]+[('l',a)for a in(.5,1,1.5,2)]+[('g',a)for a in(3,10,30,100)]
	X=M(.12,3*u)**2;T=sqrt(X);so=S(O);yo=med(O)
	nul=S((x-yo)**2 if A(x-yo)<T else 2*T*A(x-yo)-X for x in O)
	@cache
	def fit(y,c,d):
		if c=='s':a=[float(x>=y)for x in N]
		elif c=='b':
			H,P=d;a=[log1p(P*(0 if x<=y else 1 if x>=y+H else(x-y)/H))for x in N]
		elif c=='g':a=[log1p((x-y)/d)if x>y else 0. for x in N]
		else:a=[((x-y)/100)**d if x>y else 0. for x in N]
		D=S(a);Q=S(v*v for v in a);K=V*Q-D*D
		if K<1e-12:return None
		G=M(0.,(V*S(p*q for p,q in Z(a,O))-D*so)/K);l=(so-G*D)/V;e=0.
		for s2,a2 in Z(O,a):
			v=A(s2-l-G*a2);e+=v*v if v<T else 2*T*v-X
		return e,y,c,d,G,l
	sb=rb=None
	for j in cd:
		if not okw(t,j):continue
		for c,d in sh:
			e=fit(j,c,d)
			if e is None:continue
			if c in('s','b'):
				if sb is None or e[0]<sb[0]:sb=e
			elif rb is None or e[0]<rb[0]:rb=e
	def ref(r,rad,sh2=None):
		if r is None:return r
		Bb=[x for x in t if A(x-r[1])<=rad]
		if sh2 is None:
			Bb+=[(t[i]+t[i+1])/2 for i in R(L(t)-1)if t[i+1]-t[i]>2 and A((t[i]+t[i+1])/2-r[1])<=rad]
			if L(Bb)>60:Bb=[Bb[i*(L(Bb)-1)//59]for i in R(60)]
		elif L(Bb)>10:Bb=[Bb[i*(L(Bb)-1)//9]for i in R(10)]
		for e in B(Bb):
			if not okw(t,e):continue
			for c,d in(sh2 or[(r[2],r[3])]):
				C=fit(e,c,d)
				if C and(C[0]<r[0]*.999 or(C[0]<=r[0]*1.002 and e>r[1])):r=C
		return r
	sb=ref(ref(sb,20),5,[(c,d)for c,d in sh if c in('s','b')])
	rb=ref(ref(rb,20),5,[(c,d)for c,d in sh if c not in('s','b')])
	if sb is None or rb is None:return None
	best=m(sb,rb)
	eff=best[4]*shv(t[-1],best[1],best[2],best[3])
	base=med(z[:M(6,m(L(z)//4,bl(t,best[1])))])
	if eff<M(.13,1.7*u)or nul-best[0]<.1*M(nul,1e-12)or med(z[-M(7,L(z)//5):])-base<M(.13,1.7*u):return None
	return best,sb,rb,nul
def spk(t,z,u):
	K=L(z)
	if K<15:return None
	out=[];E=6
	while E<K-3:
		I=med(z[M(0,E-25):E]);md=M(.22,3*u,2.5*mad(z[M(0,E-25):E]))
		if z[E]<=I+md:E+=1;continue
		H=E
		while H+1<K and z[H+1]>I+md:H+=1
		if H>=K-2:
			r=M(R(E,K),key=lambda i:z[i])
			if z[r]-med(z[-M(5,K//8):])>M(.22,3*u):
				H=r
				while H+1<K-2 and z[H+1]>z[r]-.7*(z[r]-I):H+=1
		if H-E>=1 and(t[H]-t[E]>=1 or H==E+1)and H+2<K and okw(t,t[E]):
			l=M(z[E:H+1]);s2=med(z[H+1:m(K,H+9)])
			pk=M(z[E:E+2])
			U=t[E]-t[E-1]>=5 and pk>=l-.03 and med(z[E+(H-E+1)//2:H+1])<pk-.08
			P=med(z[-M(5,K//8):]);V=l-I
			Q=l-s2>M(.13,1.8*u)and(A(P-I)<M(.18,2*u)or(l-P)/V>=.55)
			if H+2>=K:Q=False
			thr=I+.5*(l-I);eps=0;a=0
			while a<K:
				if z[a]>thr and(t[a]<t[E]-10 or t[a]>t[H]+10):
					j=a
					while j+1<K and z[j+1]>thr:j+=1
					if j-a>=1:eps+=1
					a=j+1
				else:a+=1
			if P-I>M(.3,2*u)and med(z[H+1:])-I>M(.3,2*u):Q=False
			if Q and not U and eps<2 and l-I>M(.3,3.5*u)and med(z[E:H+1])-I>M(.22,2.5*mad(z[:M(6,K//3)])):out.append((E,H,I))
		E=H+1
	if not out:return None
	E,H,I=out[0]
	if E>1:
		n=E;thr=I+M(.04,.6*u,.1*(M(z[E:H+1])-I))
		while n>1 and med(z[M(0,n-3):n])>thr:n-=1
		E=n
	return E
def modes(q):
	D=B(q)
	if not D:return[]
	b=[D[0]];e=[]
	for f in D[1:]:
		if f-b[-1]>.25:
			if L(b)>=3:e.append(med(b))
			b=[f]
		else:b.append(f)
	if L(b)>=3:e.append(med(b))
	return e
def twol(z):
	n=L(z)
	if n<20:return None
	s=B(z);c0,c1=s[n//4],s[3*n//4]
	if c1-c0<.3:return None
	for _ in R(25):
		g0=[x for x in z if A(x-c0)<=A(x-c1)];g1=[x for x in z if A(x-c0)>A(x-c1)]
		if L(g0)<5 or L(g1)<5:return None
		n0,n1=med(g0),med(g1)
		if A(n0-c0)<1e-9 and A(n1-c1)<1e-9:c0,c1=n0,n1;break
		c0,c1=n0,n1
	if c1-c0<.3:return None
	g0=[x for x in z if A(x-c0)<=A(x-c1)];g1=[x for x in z if A(x-c0)>A(x-c1)]
	if L(g0)<5 or L(g1)<5 or mad(g0)>.12 or mad(g1)>.12:return None
	return c0,c1
def astep(t,z):
	K=L(t)
	if K<12:return None
	n=M(.015,1.05*mad([b-a for a,b in Z(z,z[1:])]))
	for E in heapq.nlargest(8,R(1,K),key=lambda i:A(z[i]-z[i-1])):
		if z[E]-z[E-1]<=M(.13,3*n)or not okw(t,t[E]):continue
		l=med(z[M(0,E-12):E]);O=med(z[E:]);P=med(z[M(E,K-12):])
		if O-l<=M(.13,3*n)or A(l-med(z[:M(6,m(E,K//4))]))>.16 or A(P-O)>.12 or med(z[E:])<=l+.13 or med(z[-M(7,m(K-E,K//8)):])<=l+.13:continue
		if z[E]-z[E-1]<.5*(O-l):continue
		if A(slope(t[E:],z[E:]))*(t[-1]-t[E])>.3*(O-l):continue
		if A(slope(t[:E],z[:E]))*(t[E]-t[0])>.3*(O-l)and z[E]-z[E-1]<.9*(O-l):continue
		if mad(z[M(0,E-12):E])>.16 or mad(z[E:])>.16:continue
		qq=M(6,E-8);rr=m(K-7,E+8);mm=[]
		for H in R(qq,rr+1):
			if not okw(t,t[H]):continue
			s2=med(z[M(0,H-25):H]);U=med(z[H:m(K,H+25)])
			v=S(m(A(a-s2),.3)for a in z[M(0,E-25):H])+S(m(A(a-U),.3)for a in z[H:m(K,E+25)])
			mm.append((v,H))
		H=m(mm)[1]if mm else E
		return t[E]if z[E]-z[E-1]>.3 and A(t[E]-t[H])<10 else t[H]
	return None
def opstep(t,z):
	F=L(z)
	if F<30 or F>2000:return None
	R0,U=t,z
	if F>400:t,z,_=bns(t,z,400);F=L(z)
	if L(modes(z[:F//3]))<2 or L(modes(z[-F//3:]))<2:return None
	if med(z[-M(7,F//4):])-med(z[:M(6,F//4)])<.13:return None
	def sc(idx,tt,zz):
		l,r=modes(zz[:idx]),modes(zz[idx:])
		if L(l)<2 or L(l)!=L(r):return None
		ds=[b-a for a,b in Z(l,r)]
		if med(ds)<=.13 or M(ds)-m(ds)>.16:return None
		return S(m((a-b)**2 for b in l)for a in zz[:idx])+S(m((a-b)**2 for b in r)for a in zz[idx:]),tt[idx]
	def scan(tt,zz,ids):
		h=None
		for idx in ids:
			if okw(tt,tt[idx]):
				r=sc(idx,tt,zz)
				if r and(h is None or r[0]<h[0]*.999):h=r
		return h
	b0=scan(t,z,R(6,F-7,(F+66)//80))
	if b0 and R0 is not t:
		lo=M(6,bl(U,b0[1]-10));hi=m(L(U)-7,br(U,b0[1]+10))
		r0=scan(R0,U,R(lo,hi,M(1,(hi-lo+11)//12)))
		if r0:b0=r0
	return b0[1]if b0 else None
def rc(t,z,end):
	K=L(z);W=None
	for n in R(5,1,-1):
		if K-n<6:continue
		f=z[-n:];e=z[M(0,K-n-25):K-n];l=med(e)
		if med(f)<=l+M(.16,1.6*mad(e))or m(f)<=l+.13:continue
		if end-(t[-n-1]+t[-n])/2>=7 or t[-n]-t[-n-1]>=7:continue
		if f[-1]<=l+M(.16,1.6*mad(e)):continue
		if f[-1]-l<.45*(med(f)-l):continue
		s=K-n
		while s>0 and z[s-1]>l+.13:s-=1
		if s>0 and t[s]-t[s-1]>=7 and f[-1]<z[s]-.15:continue
		if W is None:W=[med(z[i:i+6])for i in R(K-5)]
		if any(W[i]>=m(f)-.08 for i in R(0,M(0,K-n-5))):continue
		return n
	return None
def decyc(t,z):
	E=L(t)
	if E<35 or E>2000:return None
	r=[b-a for a,b in Z(t,t[1:])];md=med(r)
	if md<=0 or M(A(a/md-round(a/md))for a in r)>.001:return None
	n=[round((a-t[0])/md)for a in t]
	P=[med(z[M(0,i-7):i+8])for i in R(E)]
	K=None
	for H in R(2,m(64,E//4)+1):
		s2=[0.]*H;tn=[0]*H
		for o in R(E):s2[n[o]%H]+=z[o]-P[o];tn[n[o]%H]+=1
		l=[b/a if a else 0 for b,a in Z(s2,tn)]
		if M(l)-m(l)<.15:continue
		w=S((z[i]-P[i]-l[n[i]%H])**2 for i in R(E))/E
		v=w*(1+2*H/E)
		if K is None or v<K[0]:K=v,H,l
	if K is None:return None
	_,H,l=K
	X=S((z[i]-P[i])**2 for i in R(E))/E
	if K[0]>.65*X:return None
	if E//H<3:return None
	amp=M(l)-m(l)
	for half in(R(E//2),R(E//2,E)):
		s2=[0.]*H;tn=[0]*H
		for o in half:s2[n[o]%H]+=z[o]-P[o];tn[n[o]%H]+=1
		lh=[b/a if a else 0 for b,a in Z(s2,tn)]
		if M(A(a-b)for a,b in Z(lh,l))>.6*amp:return None
	return[b-l[n[i]%H]for i,b in enumerate(z)]
def slope(t,z):
	c=L(t);b=S(t);e=S(z);d=c*S(a*a for a in t)-b*b
	return(c*S(a*b for a,b in Z(t,z))-b*e)/d if d>1e-12 else 0.
def twos(t,z):
	e=[A(b-a)for a,b in Z(z,z[1:])if .3<A(b-a)<1.2]
	if L(e)<5:return None
	H=med(e)
	if H<.4:return None
	if S(A(a-H)<.12 for a in e)<.7*L(e)or mad(e)>.05:return None
	l=[0.,.02];mm=[[],[]]
	for K in R(1,L(z)):
		P=[];nn=[]
		for b in(0,1):
			q=[l[a]+m(.25,(z[K]-b*H-z[K-1]+a*H)**2)+(.003 if b!=a else 0)for a in(0,1)]
			r=m(R(2),key=lambda k:q[k]);P.append(q[r]);nn.append(r)
		mm[0].append(nn[0]);mm[1].append(nn[1]);l=P
	b=m(R(2),key=lambda k:l[k]);O=[b]
	for K in R(L(z)-2,-1,-1):b=mm[b][K];O.append(b)
	O.reverse();return[a-H*b for a,b in Z(z,O)]
def rons(t,z,y,u):
	M2=br(t,y)
	if M2<18:return y
	H,K=t[:M2],z[:M2];n=L(H)
	l=med(K[:M(6,n//3)]);q=mad(K[:M(6,n//3)])
	V=S((a-l)**2 for a in K);F=None
	PT,PK,PT2,PTK,PK2=pfx(H,K)
	for E in R(6,n-7):
		if H[E-1]-H[0]<10:continue
		O=H[E];nn=n-E-1
		st=PT[n]-PT[E+1];sz=PK[n]-PK[E+1];stz=PTK[n]-PTK[E+1];st2=PT2[n]-PT2[E+1];sz2=PK2[n]-PK2[E+1]
		r=st2-2*O*st+nn*O*O
		if r<=0:continue
		P=stz-O*sz-l*st+nn*O*l;s2=M(0.,P/r)
		pre=PK2[E+1]-2*l*PK[E+1]+(E+1)*l*l
		post=sz2-2*l*sz+nn*l*l
		U=pre+post-2*s2*P+s2*s2*r
		if F is None or U<F[0]:F=U,O,s2*(H[-1]-O)
	if F and q<.04 and F[0]<.45*V and F[2]>M(.035,1.5*q)and F[1]<y-4:y=F[1]
	E=bl(t,y)
	while z[-1]-l>2 and E>6 and E+10<=L(t)and t[E-1]-t[0]>=10 and slope(t[E:E+10],z[E:E+10])>.006 and med(z[E:E+5])>l+M(.04,u):E-=1
	return m(y,t[E])
def pfx(t,z):
	n=L(t)
	PT,PZ,PT2,PTZ,PZ2=[0.]*(n+1),[0.]*(n+1),[0.]*(n+1),[0.]*(n+1),[0.]*(n+1)
	for i in R(n):
		x,y=t[i],z[i]
		PT[i+1]=PT[i]+x;PZ[i+1]=PZ[i]+y;PT2[i+1]=PT2[i]+x*x;PTZ[i+1]=PTZ[i]+x*y;PZ2[i+1]=PZ2[i]+y*y
	return PT,PZ,PT2,PTZ,PZ2
def bsse(t,z,i,P,u=0.05):
	PT,PZ,PT2,PTZ,PZ2=P;n=L(t);o=t[i];a=PZ[i]/i;pre=PZ2[i]-i*a*a;best=None
	for j in R(i+2,n-4):
		k=t[j];n1=j-i
		st1=PT[j]-PT[i];sz1=PZ[j]-PZ[i];st21=PT2[j]-PT2[i];stz1=PTZ[j]-PTZ[i]
		n2=n-j;st2=PT[n]-PT[j];sz2=PZ[n]-PZ[j];st22=PT2[n]-PT2[j];stz2=PTZ[n]-PTZ[j]
		d=k-o
		su1=(st1-n1*o)+d*n2;su2=st2-n2*k
		su11=(st21-2*o*st1+n1*o*o)+d*d*n2;su22=st22-2*k*st2+n2*k*k;su12=d*su2
		su1z=(stz1-o*sz1)+d*sz2;su2z=stz2-k*sz2
		szz=PZ2[n]-PZ2[i];szs=sz1+sz2
		r1=su1z-a*su1;r2=su2z-a*su2
		det=su11*su22-su12*su12
		if det<=0:continue
		s1=(r1*su22-r2*su12)/det;s2=(su11*r2-su12*r1)/det
		if s1<0 or s2<0:
			if su11<=0:continue
			s1=M(0.,r1/su11);v=pre+szz-2*a*szs+(n1+n2)*a*a-2*s1*r1+s1*s1*su11
		else:
			if s1*d<M(.04,.6*u)and d>8:continue
			v=pre+szz-2*a*szs+(n1+n2)*a*a-2*s1*r1-2*s2*r2+s1*s1*su11+2*s1*s2*su12+s2*s2*su22
		if best is None or v<best:best=v
	return best
def rref(t,z,y0,u):
	n=L(t)
	if n<20:return y0
	P=pfx(t,z);PT,PZ,PT2,PTZ,PZ2=P
	i0=m(M(bl(t,y0),6),n-7)
	s0=bsse(t,z,i0,P,u)
	if s0 is None:return y0
	best=None;bi=None
	for i in R(6,n-6):
		o=t[i]
		if o<y0-20 or o>y0+12 or not okw(t,o):continue
		dp=i*PT2[i]-PT[i]*PT[i]
		if dp>0 and(i*PTZ[i]-PT[i]*PZ[i])/dp*(o-t[0])>M(.04,.7*u):continue
		v=bsse(t,z,i,P,u)
		if v is None:continue
		v*=1+.003*M(0.,y0-o)
		if best is None or v<best:best=v;bi=i
	if bi is None:return y0
	on=(t[bi-1]+t[bi])/2 if t[bi]-t[bi-1]<=4 else t[bi]
	if on<y0 and best<.97*s0:return on
	if on>y0 and best<.9*s0:
		base=med(z[:i0])
		if y0<t[0]+13 or S(z[i]>base+M(.08,1.8*u)for i in R(i0,bi))>=3:return on
	return y0
def classify(t,v,s=False):
	if L(t)!=L(v)or L(t)<4:return ID,None
	if any(a>b for a,b in Z(t,t[1:])):t,v=map(list,Z(*B(Z(t,v))))
	lz=[log(x)for x in v];am=act(lz,t)
	M2=[x for x,b in Z(t,am)if b];V=[x for x,b in Z(lz,am)if b]
	CN=None if s else rc(M2,V,M2[-1])
	if CN:
		c0=M2[-CN];data=list(Z(*[(x,y)for x,y in Z(t,v)if x<c0]))
		e0=classify(*map(list,data),True)
		if e0[0]in(SS,SR,SP)and e0[1]<c0:
			f0=classify(t,v,True)
			if f0[0]==SR and f0[1]<c0:return f0
			return e0
		return ID,None
	if L(M2)<15 or M2[-1]-M2[0]<14:return ID,None
	if L(M2)>2000:
		if M(V)-m(V)<.13:return NC,None
		AT,AU,A5=bns(M2,V);a,l=classify(AT,[exp(x)for x in AU],s)
		if a in(NC,ID):
			l=astep(M2,V);return(SS,l)if l is not None else(NC,None)
		AV=bl(M2,l-2*A5);AW=br(M2,l+2*A5)
		x=[i for i in R(M(1,AV),AW)if A(V[i]-V[i-1])>.07]
		if x:l=M2[M(x,key=lambda i:V[i]-V[i-1])]if a==SS else M2[m(x,key=lambda i:A(M2[i]-l))]
		if not okw(M2,l):return NC,None
		return a,l
	kp=dgl(M2,V);E=[M2[i]for i in kp];H=[V[i]for i in kp]
	AX=med([b-a for a,b in Z(E,E[1:])if b>a])
	for U in R(6,L(E)-1):
		if E[U]-E[U-1]<M(5,3*AX):continue
		e=med(H[M(0,U-25):U]);Y=U+1
		while Y<L(E)and E[Y]-E[U]<=10:Y+=1
		ZZ=H[U:Y]
		if L(ZZ)>=2 and ZZ[0]>e+.22 and M(ZZ[:2])>=M(ZZ)-.03 and(med(ZZ[L(ZZ)//2:])<M(ZZ[:2])-.1 or(Y==L(E)and ZZ[-1]<M(ZZ[:2])-.04)):
			l=H[Y:]
			if L(l)>=7 and E[-1]-E[Y]>=14 and med(l[:7])>e+.13 and med(l)>e+.13 and med(l[-7:])>e+.13:return SS,(E[U]+E[U-1])/2
			if not l or med(l)<e+.13:E=E[:U]+E[Y:];H=H[:U]+H[Y:];break
	if L(E)<7:return NC,None
	A7=opstep(E,H)
	if A7 is not None:return SS,A7
	A8=decyc(E,H)if L(E)<=2000 and(L(modes(H[:L(H)//2]))<2 or L(modes(H[L(H)//2:]))<2)else None
	if A8 is not None:H=A8
	c=False;n=rc(E,H,M2[-1])
	if n:c=True;E=E[:-n];H=H[:-n]
	if L(E)<7:return(ID,None)if c else(NC,None)
	Q=M(.015,1.05*mad([b-a for a,b in Z(H,H[1:])]));g,O=E,H
	r=twos(g,O)
	if r is not None:O=r;Q=M(.015,1.05*mad([b-a for a,b in Z(O,O[1:])]));H=r
	AA=spk(g,O,Q)
	if AA is not None:return SP,g[AA]
	gm=twol(O)
	if gm:
		nn=L(O);rec=True
		for s3 in(O[:nn//2],O[nn//2:]):
			for gv in gm:
				if S(A(x-gv)<.18 for x in s3)<2:rec=False
		if rec:return(ID,None)if c else(NC,None)
	AB=med(O[:M(6,L(O)//4)]);AZ=med(O[-M(5,L(O)//3):])
	if A(AZ-AB)<M(.13,2*Q)and any(med(O[i:i+5])<AB-M(.13,2*Q)for i in R(M(0,L(O)-4))):return(ID,None)if c else(NC,None)
	AC=astep(E,H)
	if AC is not None:return SS,AC
	K,J=E,H
	if med(J[-M(7,L(J)//4):])-med(J[:M(6,L(J)//4)])<M(.11,1.6*Q):return(ID,None)if c else(NC,None)
	AE=core(K,J,Q)
	if AE is None:return(ID,None)if c else(NC,None)
	hm=med(J[:M(6,L(J)//5)]);i0=bl(K,AE[0][1])
	if i0>=8 and A(med(J[-7:])-hm)<M(.13,1.7*Q)and med(J[:i0])<hm-.2:return(ID,None)if c else(NC,None)
	y,mf,sf,_=AE
	z=M(7,L(J)//3);Aa=slope(K[-z:],J[-z:])*(K[-1]-K[-z])
	AF=M(7,L(J)//4,L(K)-bl(K,K[-1]-14));Ab=slope(K[-AF:],J[-AF:])
	_,l,u,j,n,AG=mf;o=j[0]if u=='b'else 0
	Ac=A(med(J[-5:])-(AG+n*shv(K[-1],l,u,j)))<M(.05,Q)
	A0=mf[0]<=.9*sf[0]and Ac and(u=='s'or A(Ab)<.25*n*log1p(j[1])/o or(K[-1]>=l+o and mf[0]<.8*sf[0]))
	if u=='b'and o in(40,60,90,120)and n*log1p(j[1])>.35 and K[-1]>l+o+5 and mf[0]<=1.02*sf[0]and slope(K[-7:],J[-7:])<.4*n*log1p(j[1])/o and A(med(J[-7:])-AG-n*log1p(j[1]))<M(.06,Q):A0=True
	a=SS if A0 else SR
	if Aa>M(.06,1.2*Q)and not A0:a=SR
	ps=l+o if u=='b'else(l if u=='s'else None)
	ti=bl(K,M(ps if ps is not None else 0.,K[-1]-14.))
	if L(K)-ti>=4:
		ts=slope(K[ti:],J[ti:])*(K[-1]-K[ti])
		thr=M(.08,1.2*Q)if K[-1]-K[ti]>=14 else M(.15,2*Q)
		if a==SS and ts>thr and sf[0]<=1.15*mf[0]:a=SR
		elif a==SR and ps is not None and K[-1]-ps>=7 and ts<M(.04,.7*Q)and mf[0]<=1.12*sf[0]:a=SS
	if a==SR and u=='b'and not(sf[2]in('g','l')and sf[0]<=1.1*mf[0]):
		pl=AG+n*log1p(j[1]);ti14=bl(K,K[-1]-14.)
		s14=slope(K[ti14:],J[ti14:])*14 if L(K)-ti14>=4 else 0.
		mi=bl(K,l+.3*(K[-1]-l));mj=bl(K,l+.65*(K[-1]-l))
		smid=slope(K[mi:mj],J[mi:mj])*14 if mj-mi>=4 else 0.
		if A(med(J[-7:])-pl)<M(.05,Q)and mf[0]<=1.08*sf[0]and s14<.3*M(smid,.02):a=SS
	if a==SS:
		t40=bl(K,K[-1]-.4*(K[-1]-K[0]));ti14=bl(K,K[-1]-14.)
		if L(K)-t40>=6 and L(K)-ti14>=4:
			s40=slope(K[t40:],J[t40:]);s14=slope(K[ti14:],J[ti14:])*14
			mi=bl(K,l+.2*(K[-1]-l));mj=bl(K,l+.55*(K[-1]-l))
			smid=slope(K[mi:mj],J[mi:mj])if mj-mi>=4 else 0.
			psl=s14
			if ps is not None and K[-1]-ps>=7:
				tp=bl(K,ps)
				if L(K)-tp>=4:psl=slope(K[tp:],J[tp:])*14
			if s40*(K[-1]-K[t40])>M(.04,.6*Q)and s40>=.6*smid and s14>M(.04,.6*Q)and sf[0]<=1.05*mf[0]and psl>M(.04,.6*Q):a=SR
			if sf[2]in('g','l')and sf[0]<=1.05*mf[0]and s14>M(.015,.3*Q):a=SR
	y=sf if a==SR else mf;l=y[1]
	if a==SR:l=rref(K,J,rons(K,J,l,Q),Q)
	if not okw(E,l):return(ID,None)if c else(NC,None)
	return a,l
def main():
	di=os.environ.get('MAKEFUN_INPUT_DIR','/input');do=os.environ.get('MAKEFUN_OUTPUT_DIR','/output')
	os.makedirs(do,exist_ok=True)
	for en in os.scandir(di):
		if not en.name.endswith('.in')or not en.is_file():continue
		try:
			d=json.load(open(en.path,encoding='utf-8'))
			lab,on=classify(d['timestamps'],d['values']);out={'label':lab,'onset_time':on}
		except Exception:out={'label':ID,'onset_time':None}
		open(os.path.join(do,en.name[:-3]+'.out'),'w',encoding='utf-8').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
