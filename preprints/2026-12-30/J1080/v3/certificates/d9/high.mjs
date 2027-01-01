// PPW dimension-nine certificate: run with Node.js as an ES module.
const text=x=>console.log(JSON.stringify(x));

const S=10n**65n, M=9;
const Z=[0n,0n], ONE=[S,S];
function flo(a,b){if(b<0n){a=-a;b=-b}let q=a/b;if(a<0n&&a%b)q--;return q}
function cei(a,b){return -flo(-a,b)}
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);return [flo(a*S,b),cei(a*S,b)]}
function dec(x){let v=x.split("."),d=10n**BigInt(v[1]?.length||0);return rat(BigInt(v.join("")),d)}
function add(a,b){return[a[0]+b[0],a[1]+b[1]]}function neg(a){return[-a[1],-a[0]]}function sub(a,b){return add(a,neg(b))}
function mul(a,b){let c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].sort((x,y)=>x<y?-1:x>y?1:0);return[flo(c[0],S),cei(c[3],S)]}
function div(a,b){if(b[0]<=0n&&b[1]>=0n)throw "zero interval";let l=[],u=[];for(let x of a)for(let y of b){l.push(flo(x*S,y));u.push(cei(x*S,y))}return[l.reduce((x,y)=>x<y?x:y),u.reduce((x,y)=>x>y?x:y)]}
function abs(a){let x=a[0]<0n?-a[0]:a[0],y=a[1]<0n?-a[1]:a[1];return [0n,x>y?x:y]}
function num(a){return a.map(x=>Number(x)/Number(S))}
function su(a){return a.reduce(add,Z)}
function P(c,e=Array(M+1).fill(Z)){if(c.length>181){e=e.map((v,m)=>add(v,su(c.slice(181).map((x,k)=>mul(abs(x),rat(BigInt(k+182)**BigInt(m)))))));c=c.slice(0,181)}return {c,e}}
function C(x){return P([typeof x==="number"||typeof x==="bigint"?rat(x):x])}
const s=P([Z,ONE]), one=C(1), zero=C(0);
function norm(p,m){return su(p.c.map((x,k)=>mul(abs(x),rat(BigInt(k+1)**BigInt(m)))))}
function plus(p,q){return P(Array.from({length:Math.max(p.c.length,q.c.length)},(_,i)=>add(p.c[i]||Z,q.c[i]||Z)),Array.from({length:Math.min(p.e.length,q.e.length)},(_,m)=>add(p.e[m],q.e[m])))}
function minus(p,q){return plus(p,P(q.c.map(neg),q.e))}
function prod(p,q){let c=Array(p.c.length+q.c.length-1).fill(Z);for(let i=0;i<p.c.length;i++)for(let j=0;j<q.c.length;j++)c[i+j]=add(c[i+j],mul(p.c[i],q.c[j]));return P(c,Array.from({length:Math.min(p.e.length,q.e.length)},(_,m)=>add(add(mul(p.e[m],norm(q,m)),mul(q.e[m],norm(p,m))),mul(p.e[m],q.e[m]))))}
function power(p,k){let q=one;while(k--)q=prod(q,p);return q}
function dp(p){return P(p.c.slice(1).map((x,k)=>mul(x,rat(k+1))),p.e.slice(1))}
function div1(p){let c=Array(p.c.length-1).fill(Z),t=Z;for(let j=p.c.length-1;j>=1;j--){t=sub(t,p.c[j]);c[j-1]=t}return P(c,p.e.slice(1))}
function divs(p,k){return P(p.c.slice(k),p.e)}
function at1(p){let q=su(p.c);return [q[0]-p.e[0][1],q[1]+p.e[0][1]]}
function scale(p,k){return prod(p,C(k))}
function bisect(a){let l=[],r=[],v=a;while(v.length){l.push(v[0]);r.push(v[v.length-1]);v=Array.from({length:v.length-1},(_,i)=>div(add(v[i],v[i+1]),rat(2)))}return[l,r.reverse()]}
function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r}
function verify(name,p){let d=p.c.length-1,bern=Array.from({length:d+1},(_,j)=>su(p.c.slice(0,j+1).map((a,k)=>mul(a,rat(choose(j,k),choose(d,k))))));let tasks=[[bern,0]],leaves=0,mind=0,minlo=null;while(tasks.length){let [a,k]=tasks.pop();let lo=a.reduce((x,y)=>x<y[0]?x:y[0],a[0][0]);if(lo>p.e[0][1]){leaves++;mind=Math.max(mind,k);minlo=minlo===null||lo<minlo?lo:minlo;continue}if(k===20)throw "FAILED "+name+" "+JSON.stringify(num([lo,lo]));let [l,r]=bisect(a);tasks.push([l,k+1],[r,k+1])}text({name,d,leaves,depth:mind,min_lower:Number(minlo)/Number(S),error:Number(p.e[0][1])/Number(S)});return}


let al=dec("6.98793200050051995"),au=dec("6.98793200050051997"),bl=dec("8.18256145257124000"),bu=dec("8.18256145257125000");

function F(n2,z){let t=ONE,c=[t];for(let k=1;k<=50;k++){t=div(mul(neg(z),t),rat(2*k*(n2+2*k)));c.push(t)}return P(c,Array(M+1).fill(rat(1n,10n**49n)))}
let fact=1n;for(let i=1n;i<=51n;i++)fact*=i;
if(50n*17n**51n*52n**9n*(10n**49n)>=49n*fact*fact)throw "tail bound failure";
for(let [n2,xl,xu] of [[7,al,au],[9,bl,bu]]){let fl=at1(F(n2,mul(xl,xl))),fu=at1(F(n2,mul(xu,xu)));if(fl[0]<=0n||fu[1]>=0n)throw "root bracket failure "+n2+" "+JSON.stringify([num(fl),num(fu)]);text({root:n2,fl:num(fl),fu:num(fu)})}
function refine(n2,lo,hi){let L=lo[0],R=hi[1];for(let i=0;i<75;i++){let m=flo(L+R,2n),v=at1(F(n2,mul([m,m],[m,m])));if(v[0]>0n)L=m;else if(v[1]<0n)R=m;else break;}return [L,R]}
const ar=refine(7,al,au),br=refine(9,bl,bu);
if(ar[1]-ar[0]>S/10n**32n||br[1]-br[0]>S/10n**32n)throw "root refinement insufficient";
const a=mul(ar,ar),b=mul(br,br),Delta=sub(b,a), DD=sub(Delta,rat(8));
const A=div1(F(7,a)),B=div1(F(9,b)),A1=at1(A),B1=at1(B);
const AB=prod(A,B),A2B=prod(A,AB),C0=scale(power(A,2),mul(B1,B1)),E=prod(s,scale(power(B,2),mul(A1,A1)));
const P0=minus(C0,E),P2=div1(div1(P0));
const H=div1(plus(AB,scale(prod(s,minus(prod(dp(B),A),prod(dp(A),B))),2)));
const o=minus(one,s),Zeta=scale(prod(s,minus(A,prod(o,dp(A)))),2);
const th=rat(301,1000);
function G(l){let f=F(2*l+7,a);let N=scale(prod(H,plus(prod(prod(o,A),plus(scale(f,l),scale(prod(s,dp(f)),2))),prod(Zeta,f))),2);
let D=prod(A2B,f);return{f,N,D}}
verify("A>0",A);verify("B>0",B);verify("η/(1-s)>0",H);verify("p/(1-s)^2≥3/4",minus(P2,scale(C0,rat(3,4))));
for(let l of [1,2,3]){let {f,N,D}=G(l);verify("F_l positive "+l,f);let x=minus(N,scale(D,rat(2*l)));verify("Gamma "+l,divs(x,1));}
function hardy(l,k){return plus(plus(prod(prod(P2,minus(minus(prod(minus(C(l*(l+7)),scale(s,a)),power(o,2)),scale(prod(s,o),9)),scale(power(s,2),3))),A2B),scale(prod(prod(E,H),Zeta),2)),plus(scale(prod(E,A2B),mul(rat(-2),k)),scale(prod(prod(prod(E,H),s),A),2)))}
{let {f,N,D}=G(4);verify("F4 positive",f);verify("Gamma4>20/3",minus(N,scale(D,rat(20,3))));}
const {f,N,D}=G(1),t=plus(scale(power(s,4),rat(13,10)),scale(power(s,8),rat(33,25)));
const negv=prod(prod(plus(P0,scale(C0,th)),plus(prod(f,plus(plus(scale(t,9),scale(prod(s,dp(t)),2)),power(t,2))),scale(prod(prod(s,dp(f)),t),4))),A2B);
const posv=prod(E,plus(minus(N,scale(D,2)),scale(prod(prod(prod(prod(o,H),t),A),f),2)));
verify("V1",divs(minus(posv,negv),2));
const KN0=hardy(5,rat(3,100));verify("k Hardy positive minimum 5",KN0);
const KD=scale(prod(E,A2B),2);
function generate(l){
function F(n,z){let term=1,sum=1;for(let k=1;k<60;k++){term*=-z/(4*k*(n+k));sum+=term;}return sum;}
function root(n,lo,hi){for(let i=0;i<60;i++){let mid=(lo+hi)/2;if(F(n,mid*mid)>0)lo=mid;else hi=mid;}return (lo+hi)/2;}
const d=9,nu=d/2-1,a=root(nu,6,7)**2,b=root(nu+1,8,9)**2,D=b-a-(d-1);
function coeff(n,z){let c=[1];for(let k=1;k<51;k++)c[k]=-c[k-1]*z/(4*k*(n+k));return c}
function div1(c){let q=[],t=0;for(let i=c.length-1;i>=1;i--){t-=c[i];q[i-1]=t}return q}
function pval(c,s){let q=0;for(let i=c.length-1;i>=0;i--)q=q*s+c[i];return q}
function dp(c){return c.slice(1).map((v,i)=>v*(i+1))}
let A=div1(coeff(nu,a)),B=div1(coeff(nu+1,b)),A1=pval(A,1),B1=pval(B,1);
function vals(s){let av=pval(A,s),bv=pval(B,s),ap=pval(dp(A),s),bp=pval(dp(B),s);let w=s*(bv*A1/av/B1)**2;let η=1+2*s*(bp/bv-ap/av),ζ=2*s/(1-s)-2*s*ap/av;
return {w,p:1-w,η,ζ,L:l=>l-a*s/(2*(nu+l+1))*F(nu+l+1,a*s)/F(nu+l,a*s),G:l=>2*η*(l-a*s/(2*(nu+l+1))*F(nu+l+1,a*s)/F(nu+l,a*s)+ζ)}}

const theta=.301,q=27/8,K=150;
function ex(r){let x=r-1,Z=1+K*x*x,p=q*x*x/Z**2,dp=2*q*x*(1-K*x*x)/Z**3,ddp=2*q*(1-8*K*x*x+3*K*K*x**4)/Z**4,w=1-p,V=w*((b-a)-8/r**2)-ddp/2-dp*dp/(4*w)-4*dp/r;return{p,w,V:V*r*r}}
function vr(r){if(r<1){let {p,w,η,ζ}=vals(r*r);return{p,w,V:2*w*η*ζ}}return ex(r)}
function solve(a,b,c,f){let n=b.length,d=Array(n),x=Array(n);d[0]=b[0];x[0]=f[0];for(let i=1;i<n;i++){let t=a[i]/d[i-1];d[i]=b[i]-t*c[i-1];x[i]=f[i]-t*x[i-1]}x[n-1]/=d[n-1];for(let i=n-2;i>=0;i--)x[i]=(x[i]-c[i]*x[i+1])/d[i];return x}
function operator(l,h=.001,R=5){let c=l*(l+7),n=Math.round(R/h)-1,aa=[],ab=[],ac=[],ba=[],bb=[],bc=[],cc=[];
for(let i=0;i<n;i++){let r=(i+1)*h,{p,w,V}=vr(r),rl=r-h/2,rr=r+h/2,pl=vr(rl).p,pr=vr(rr).p,dL=rl**8/h**2,dR=rr**8/h**2,m=r**6;aa[i]=-pl*dL;ac[i]=-pr*dR;ab[i]=-aa[i]-ac[i]+m*(p*(c-a*r*r)+V);ba[i]=-(pl+theta)*dL;bc[i]=-(pr+theta)*dR;bb[i]=-ba[i]-bc[i]+m*((p+theta)*(c-a*r*r)+V+14*w);cc[i]=2*w*Math.sqrt(c)*m}
let f=Array.from({length:n},(_,i)=>Math.exp(-(((i+1)*h-1)**2)*10)),rho=0;let u;for(let z=0;z<60;z++){u=solve(aa,ab,ac,f.map((x,i)=>x*cc[i]));let v=solve(ba,bb,bc,u.map((x,i)=>x*cc[i]));rho=v.reduce((s,x,i)=>s+x*f[i],0)/f.reduce((s,x)=>s+x*x,0);let m=Math.max(...v);f=v.map(x=>x/m)}u=solve(aa,ab,ac,f.map((x,i)=>x*cc[i]));return {rho,u,z:f};}

 let hh=.0002,{rho,u,z}=operator(l,hh,6),slope=(arr,i,r)=>r*(Math.log(arr[i+1])-Math.log(arr[i-1]))/(2*hh);
 let U=[],V=[];for(let j=300;j<=3000;j++){let r=j/1000,i=5*j-1;U.push(Math.round(1e8*slope(u,i,r)));V.push(Math.round(1e8*(slope(z,i,r)+.5*Math.max(0,r-1.5)**2)));}
 let UL=Math.round(1e8*slope(u,4999-3,1-3*hh)),UR=Math.round(1e8*slope(u,4999+3,1+3*hh));return{U,V,UL,UR,rho};}
function square(x){let a=x[0]*x[0],b=x[1]*x[1],lo=x[0]<=0n&&x[1]>=0n?0n:a<b?a:b;return[flo(lo,S),cei(a>b?a:b,S)]}
function ivpow(a,n){let r=ONE;while(n--)r=mul(r,a);return r}
function iva(x){return [x,x]}
function evalMid(p,x){let m=flo(x[0]+x[1],2n),rad=(m-x[0])>(x[1]-m)?m-x[0]:x[1]-m,v=Z;for(let i=p.c.length-1;i>=0;i--)v=add(mul(v,iva(m)),p.c[i]);let err=add(p.e[0],mul(p.lip,iva(rad)))[1];return[v[0]-err,v[1]+err]}
function lips(p){let v=dp(p),d=v.c.length-1,bern=Array.from({length:d+1},(_,j)=>su(v.c.slice(0,j+1).map((a,k)=>mul(a,rat(choose(j,k),choose(d,k))))));p.lip=add([0n,bern.reduce((z,x)=>{let t=abs(x)[1];return z>t?z:t},0n)],v.e[0]);return p}
for(let p of [A,B,P2,H,Zeta])lips(p);

function makeFloat(p,recurse=true){let r={c:p.c.map(fromBig),e:p.e.map(fromBig),lip:fromBig(p.lip)};if(recurse)r.d=makeFloat(lips(dp(p)),false);return r}
const buf=new ArrayBuffer(8),fv=new Float64Array(buf),bv=new BigUint64Array(buf);
function down(x){if(!Number.isFinite(x))throw "nonfinite down";if(x===0)return -Number.MIN_VALUE;fv[0]=x;bv[0]+=x>0?-1n:1n;return fv[0]}
function up(x){if(!Number.isFinite(x))throw "nonfinite up";if(x===0)return Number.MIN_VALUE;fv[0]=x;bv[0]+=x>0?1n:-1n;return fv[0]}
function cmpScaled(x,N){fv[0]=x;let v=bv[0],sg=(v>>63n)?-1n:1n,ex=Number((v>>52n)&2047n),m=v&((1n<<52n)-1n);let e;if(ex===0)e=-1074;else{m+=1n<<52n;e=ex-1075;}let L=sg*m*S,R=N;if(e>=0)L<<=BigInt(e);else R<<=BigInt(-e);return L<R?-1:L>R?1:0}
function fromBig(x){let l=Number(x[0])/Number(S),r=Number(x[1])/Number(S);while(cmpScaled(l,x[0])>0)l=down(l);while(cmpScaled(r,x[1])<0)r=up(r);return[l,r]}
const As=makeFloat(A),Bs=makeFloat(B),P2s=makeFloat(P2),Hs=makeFloat(H),Zs=makeFloat(Zeta),A1s=fromBig(A1),B1s=fromBig(B1),as=fromBig(a),ths=fromBig(th),Deltas=fromBig(Delta);
const medData=[];const bigRat=rat;
{
 const A=As,B=Bs,P2=P2s,H=Hs,Zeta=Zs,A1=A1s,B1=B1s,a=as,th=ths,Delta=Deltas;
 const dn=y=>y-(Math.abs(y)*1e-14+1e-300),uu=y=>y+(Math.abs(y)*1e-14+1e-300);
 const add=(a,b)=>[dn(a[0]+b[0]),uu(a[1]+b[1])],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>{let t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return[dn(Math.min(...t)),uu(Math.max(...t))]},div=(a,b)=>{if(b[0]<=0&&b[1]>=0)throw "zero";return mul(a,[dn(1/b[1]),uu(1/b[0])])},square=a=>{let x=a[0]*a[0],y=a[1]*a[1];return[a[0]<=0&&a[1]>=0?0:dn(Math.min(x,y)),uu(Math.max(x,y))]},rat=(a,b=1)=>fromBig(bigRat(a,b)),ONE=[1,1],Z=[0,0],lam=rat(2,5),eMin=rat(3,100),ivmin=(a,b)=>[Math.min(a[0],b[0]),Math.min(a[1],b[1])];
 function prep(p){p.mid=p.c.map(v=>(v[0]+v[1])/2);let rad=0,norm=0;for(let i=0;i<p.c.length;i++){rad=uu(rad+uu(Math.max(p.mid[i]-p.c[i][0],p.c[i][1]-p.mid[i])));norm=uu(norm+Math.abs(p.mid[i]));}p.fastErr=uu(rad+uu(1e-12*norm)+1e-290);if(p.d)prep(p.d)}
 for(let p of [A,B,P2,H,Zeta])prep(p);
 function peval(p,m){let v=0;for(let i=p.mid.length-1;i>=0;i--)v=v*m+p.mid[i];return v;}
 function evalMid(p,x){let m=Math.max(0,Math.min(1,(x[0]+x[1])/2)),rad=uu(Math.max(m-x[0],x[1]-m)),v=peval(p,m),dv=peval(p.d,m),localLip=uu(uu(Math.abs(dv)+p.d.fastErr+p.d.e[0][1])+uu(p.d.lip[1]*rad));let err=uu(uu(p.e[0][1]+p.fastErr)+uu(Math.min(p.lip[1],localLip)*rad));return[dn(v-err),uu(v+err)]}
 

const eps=rat(3,1000),alpha=rat(9,500),q=rat(27,8),Kg=rat(150),bv=rat(49,50),shift=rat(21,4);
function compact(u,x,side){
 let inside=side===-1,delta=mul(u,x),r=inside?sub(ONE,delta):add(ONE,delta),s=square(r),u2=square(u),C_u=add(ONE,mul(rat(7),u)),f=div(ONE,add(ONE,mul(alpha,x))),ff=square(f),beta=mul(bv,add(ONE,mul(rat(8),u))),HH=add(ONE,x),B0=sub(ONE,div(r,HH));
 let p,w,rdp,V,N;
 if(inside){
 let rp1=add(ONE,r),X=mul(x,rp1),o=mul(u,X),av=evalMid(A,s),bv0=evalMid(B,s),pv=evalMid(P2,s),hv=evalMid(H,s),zv=evalMid(Zeta,s),C0=mul(square(av),square(B1)),p0=div(pv,C0),h=div(hv,mul(av,bv0)),eta=mul(o,h);p=mul(square(o),p0);w=sub(ONE,p);rdp=neg(mul(mul(rat(2),w),eta));V=mul(mul(rat(2),w),div(mul(hv,zv),mul(square(av),bv0)));
 let a0=sub(sub(sub(sub(C_u,mul(mul(u2,a),s)),mul(mul(alpha,r),ff)),ff),mul(mul(rat(7),u),f));
 N=add(add(mul(mul(p0,square(X)),a0),V),mul(mul(mul(mul(rat(2),w),h),X),f));
 }else{
 let Zg=add(ONE,mul(Kg,square(delta))),Z2=square(Zg),p0=div(q,Z2),dp0=div(mul(mul(rat(2),q),sub(ONE,mul(Kg,square(delta)))),mul(Z2,Zg)),dp=mul(delta,dp0),ddp=div(mul(mul(rat(2),q),add(sub(ONE,mul(mul(rat(8),Kg),square(delta))),mul(mul(rat(3),square(Kg)),square(square(delta))))),square(Z2));
 p=mul(square(delta),p0);w=sub(ONE,p);rdp=mul(r,dp);V=sub(sub(sub(mul(w,sub(mul(Delta,s),rat(8))),mul(mul(s,ddp),rat(1,2))),div(mul(s,square(dp)),mul(rat(4),w))),mul(mul(rat(4),r),dp));
 let a0=add(sub(sub(sub(C_u,mul(mul(u2,a),s)),mul(mul(alpha,r),ff)),ff),mul(mul(rat(7),u),f));
 N=add(add(mul(mul(p0,square(x)),a0),V),mul(mul(mul(r,dp0),x),f));
 }
 let k=sub(div(N,mul(rat(2),w)),eps);if(k[0]<=0)throw "k";
 let A0=add(p,th),Lu=sub(mul(mul(mul(rat(-side),beta),B0),f),mul(shift,u)),J=mul(mul(beta,r),add(div(mul(inside?neg(add(ONE,u)):sub(u,ONE),f),square(HH)),mul(mul(B0,alpha),ff)));
 let P=sub(A0,div(mul(rat(2),w),k));P=add(P,mul(div(u2,C_u),add(sub(V,mul(mul(A0,a),s)),mul(rat(14),w))));
 P=sub(P,div(mul(A0,add(add(J,square(Lu)),mul(mul(rat(7),u),Lu))),C_u));
 P=sub(P,div(mul(mul(rdp,u),Lu),C_u));return {P,k};
}
function boxCheckF(name,side,U,X){let tasks=[[U,X,0]],leaves=0,depth=0,minlo=1e100,klo=1e100,steps=0;while(tasks.length){let [u,x,d]=tasks.pop(),v;try{v=compact(u,x,side)}catch(e){}if(v&&v.P[0]>0&&v.k[0]>0){leaves++;depth=Math.max(depth,d);minlo=Math.min(minlo,v.P[0]);klo=Math.min(klo,v.k[0]);continue}if(d===44)throw "box failed "+name+" "+JSON.stringify({u,x,v});let splitU=(u[1]-u[0])>(x[1]-x[0])*.003;if(splitU){let m=(u[0]+u[1])/2;if(!(m>u[0]&&m<u[1]))throw "no split";tasks.push([[u[0],m],x,d+1],[[m,u[1]],x,d+1]);}else{let m=(x[0]+x[1])/2;if(!(m>x[0]&&m<x[1]))throw "no split";tasks.push([u,[x[0],m],d+1],[u,[m,x[1]],d+1])}if(++steps%10000===0)text({name,steps,leaves,depth,minlo})}text({name,leaves,depth,minlo,klo,steps});}
boxCheckF("d9 high inside near",-1,[0,rat(1,120)[1]],[0,20]);
boxCheckF("d9 high outside near",1,[0,rat(1,120)[1]],[0,100]);
}