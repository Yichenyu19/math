// Independent PPW9 checker C++17. Compile without fast-math; standard binary64, no fused operations.
#include <cmath>
#include <cstdio>
#include <vector>
#include <limits>
#include <algorithm>
#include <stdexcept>
#include <cstdlib>
using namespace std;
struct I{double l,h;I(double v=0):l(v),h(v){} I(double a,double b):l(a),h(b){}};
double dn(double x){return nextafter(x,-INFINITY);}double up(double x){return nextafter(x,INFINITY);}
I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};} I operator-(I a){return {-a.h,-a.l};} I operator-(I a,I b){return a+-b;}
I operator*(I a,I b){double v[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};return {dn(*min_element(v,v+4)),up(*max_element(v,v+4))};}
I operator/(I a,I b){if(b.l*b.h<=0)throw 1;return a*I(dn(1/b.h),up(1/b.l));}
I sq(I a){if(a.l>=0)return {dn(a.l*a.l),up(a.h*a.h)};if(a.h<=0)return sq(-a);return {0,up(max(a.l*a.l,a.h*a.h))};}
I q(long long a,long long b=1){return I(double(a))/I(double(b));}
#include "independent_coeff.hpp"
I hor(const I *v,I t,I err){I w=v[29];for(int i=28;i>=0;--i)w=w*t+v[i];return w+err;}
const I th=q(301,1000),qq=q(27,8),alpha=q(9,500),shift=q(21,4);
struct M{I p,w,v,rp,ws,vws,eta,p2,h;};
M inte(I s,I t){
 // t is 1-s; only t in [0,1] is needed.
 t.l=max(t.l,0.);t.h=min(t.h,1.);if(t.l>t.h)throw 1;
 I A0=hor(A,t,Aerr),B0=hor(B,t,Berr),H0=hor(H,t,Herr),Z=hor(Zed,t,Zederr);
 I p2=hor(P2,t,P2err)/sq(A0),ws=sq(B0/A0),w=s*ws,h=H0/(A0*B0),eta=t*h, vws=2*ws*h*Z/A0;
 return {sq(t)*p2,w,s*vws,-2*w*eta,ws,vws,eta,p2,h};}
M exte(I r,I d){I s=sq(r),z=1+150*sq(d),y=150*sq(d),p=qq*sq(d/z),w=1-p;
 I dp=2*qq*d*(1-y)/(z*sq(z)),dd=2*qq*(1-8*y+3*sq(y))/sq(sq(z));
 I V=w*((bb-aa)*s-8)-s*(dd/2+sq(dp)/(4*w))-4*r*dp;
 return {p,w,V,r*dp,I(),I(),I(),qq/sq(z),2*qq*(1-y)/(z*sq(z))};}
struct Verdict{I p,k;};
struct Cnt{long long n=0;int d=0;double p=INFINITY,k=INFINITY;void ok(Verdict z,int d0){n++;d=max(d,d0);p=min(p,z.p.l);k=min(k,z.k.l);}};
template<class F>void run1(Cnt &ct,F &ev,I x,int d=0){
 try{Verdict z=ev(x);if(z.p.l>0&&z.k.l>0){ct.ok(z,d);return;}}catch(int){}
 if(d>35)throw runtime_error("one-dimensional box unresolved");
 double mid=x.l+(x.h-x.l)/2;run1(ct,ev,{x.l,mid},d+1);run1(ct,ev,{mid,x.h},d+1);}
Verdict nearhigh(I u,I x,bool in){
 I ff=1/(1+alpha*x),gg=1/(1+x),d=u*x,r=in?1-d:1+d,s=sq(r),cu=1+7*u,beta=q(49,50)*(1+8*u);
 I T=x*(1+r),t=u*T; M m=in?inte(s,t):exte(r,d); I lsgn=in?1:-1;
 // Scaled logs. E=(1-r/(1+x))=(1+/-u)x/(1+x) evaluated without subtraction.
 I E=(in?1+u:1-u)*x*gg,L=lsgn*beta*E*ff-shift*u;
 I D=beta*r*((in?-(1+u):u-1)*sq(gg)*ff+E*alpha*sq(ff));
 I Sq=m.p2*sq(in?T:x)*(cu-sq(u)*aa*s-(alpha*r+1)*sq(ff)-lsgn*7*u*ff)+m.v
      +(in?2*m.w*m.h*T*ff:r*m.h*x*ff);
 I k=Sq/(2*m.w)-q(3,1000);if(k.l<=0)throw 1;
 I en=(m.p+th)*(cu-aa*s*sq(u)-D-sq(L)-7*u*L)+sq(u)*(m.v+14*m.w)-m.rp*u*L;
 return {en/cu-2*m.w/k,k};}
void run2(Cnt&ct,I u,I x,bool in,int d=0){
 try{Verdict v=nearhigh(u,x,in);if(v.p.l>0&&v.k.l>0){ct.ok(v,d);return;}}catch(int){}
 if(d>44)throw runtime_error("compact box unresolved");
 if((u.h-u.l)*120>(x.h-x.l)/(in?20:100)){double m=(u.l+u.h)/2;run2(ct,{u.l,m},x,in,d+1);run2(ct,{m,u.h},x,in,d+1);}
 else{double m=(x.l+x.h)/2;run2(ct,u,{x.l,m},in,d+1);run2(ct,u,{m,x.h},in,d+1);}}
Verdict origin(int l,I s,I su,I sv){M m=inte(s,1-s);I a=m.p+th;auto f=[&](I e){return e*(2*l+9-e*s)-aa;};
 I U=l-su*s,V=l-sv*s,k=(m.p*f(su)/m.ws+m.vws/m.ws+2*m.eta*U)/2-q(1,1000);
 if(k.l<=0)throw 1;I c=l*(l+7);
 return {(a*f(sv)+m.vws+14*m.ws-2*m.ws*c/k+2*m.ws*m.eta*V)/c,k};}
Verdict medium(int l,I r,I u,I v,I du,I dv,bool in){I s=sq(r);M m=in?inte(s,1-s):exte(r,r-1);I c=l*(l+7);
 auto f=[&](I y,I dy){return (l-y)*(l+7+y)-r*dy-aa*s;};
 I nr=m.p*f(u,du)+m.v-m.rp*u,k=nr/(2*m.w)-q(1,1000);
 if(k.l<=0)throw 1;return {((m.p+th)*f(v,dv)+m.v-m.rp*v+14*m.w-2*m.w*c/k)/c,k};}
void ext_trace(int c,int j,double target){
 const int N=20000;I end=q(4)+8*q(16,5);double k=end.l;
 for(int i=8*N;i>N;i--){I r(q(i-1,N).l,q(i,N).h);M m=exte(r,r-1);I ak=m.p+th;
 if((m.rp/ak).h>1||k<4)throw runtime_error("Riccati monotonicity");
 I val=((sq(k)-7*k-c)+aa*sq(r)-(m.v-2*j*m.w+m.rp*k)/ak)/r;
 k=(I(k)-q(1,N)*max(0.,val.h)).l;}
 if(k<=target)throw runtime_error("trace");printf("trace c=%d j=%d k_lower=%.13g\n",c,j,k);}
int main(int argc,char**argv){static_assert(numeric_limits<double>::is_iec559);if(argc!=2)return 2;
 int mode=atoi(argv[1]);if(mode==1||mode==2){bool in=mode==1;Cnt ct;run2(ct,{0,q(1,120).h},{0,in?20.:100.},in);printf("high %s leaves=%lld depth=%d lower(P/c)=%.13g lower(k)=%.13g\n",in?"interior":"exterior",ct.n,ct.d,ct.p,ct.k);return 0;}
 if(mode==3){ext_trace(8,1,q(269,50).h);ext_trace(0,0,q(5,2).h);return 0;}
 if(mode!=0)return 2;
 for(int l=5;l<=119;l++){int el,n;long long ul,ur;
 if(scanf("%d %d %lld %lld",&el,&n,&ul,&ur)!=4||el!=l||n<2701||n>3200)throw runtime_error("witness header");
 vector<int>j(n);vector<long long>U(n),V(n);for(int i=0;i<n;++i){if(scanf("%d%lld%lld",&j[i],&U[i],&V[i])!=3||llabs(U[i])>(1LL<<50)||llabs(V[i])>(1LL<<50)||(i&&j[i]<=j[i-1]))throw runtime_error("witness");}
 if(llabs(ul)>(1LL<<50)||llabs(ur)>(1LL<<50)||j.front()!=1500||j.back()!=15000||find(j.begin(),j.end(),5000)==j.end())throw runtime_error("grid");
 Cnt ct;I su=(l-q(U.front(),100000000)-q(1,10000))/q(9,100),sv=(l-q(V.front(),100000000)-q(1,10000))/q(9,100);
 auto low=[&](I s){return origin(l,s,su,sv);};run1(ct,low,{0,q(9,100).h});
 for(int i=1;i<n;i++){int a=j[i-1],b=j[i];I r0=q(a,5000),r1=q(b,5000),ua=q(a==5000?ur:U[i-1],100000000),ub=q(b==5000?ul:U[i],100000000),va=q(V[i-1],100000000),vb=q(V[i],100000000),du=(ub-ua)*q(5000,b-a),dv=(vb-va)*q(5000,b-a);bool in=b<=5000;
 auto check=[&](I r){return medium(l,r,ua+(r-r0)*du,va+(r-r0)*dv,du,dv,in);};run1(ct,check,{r0.l,r1.h});}
 printf("l=%d leaves=%lld depth=%d lower(P/c)=%.13g lower(k)=%.13g\n",l,ct.n,ct.d,ct.p,ct.k);fflush(stdout);}
 char ch;if(scanf(" %c",&ch)!=EOF)return 3;return 0;}
