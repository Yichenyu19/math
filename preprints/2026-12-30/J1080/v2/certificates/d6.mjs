// MFX private exact certificate; Node.js run: node thisfile.mjs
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
function P(c,e=Array(M+1).fill(Z)){if(c.length>111){e=e.map((v,m)=>add(v,su(c.slice(111).map((x,k)=>mul(abs(x),rat(BigInt(k+112)**BigInt(m)))))));c=c.slice(0,111)}return {c,e}}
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


let al=dec("5.13562230184068255"),au=dec("5.13562230184068257"),bl=dec("6.38016189592398350"),bu=dec("6.38016189592398352");

function F(n2,z){let t=ONE,c=[t];for(let k=1;k<=35;k++){t=div(mul(neg(z),t),rat(2*k*(n2+2*k)));c.push(t)}return P(c,Array(M+1).fill(rat(1n,10n**30n)))}
let fact=1n;for(let i=1n;i<=36n;i++)fact*=i;
if(50n*11n**36n*37n**9n*(10n**30n)>=49n*fact*fact)throw "tail bound failure";
for(let [n2,xl,xu] of [[4,al,au],[6,bl,bu]]){let fl=at1(F(n2,mul(xl,xl))),fu=at1(F(n2,mul(xu,xu)));if(fl[0]<=0n||fu[1]>=0n)throw "root bracket failure "+n2+" "+JSON.stringify([num(fl),num(fu)]);text({root:n2,fl:num(fl),fu:num(fu)})}
function refine(n2,lo,hi){let L=lo[0],R=hi[1];for(let i=0;i<45;i++){let m=flo(L+R,2n),v=at1(F(n2,mul([m,m],[m,m])));if(v[0]>0n)L=m;else if(v[1]<0n)R=m;else break;}return [L,R]}
const ar=refine(4,al,au),br=refine(6,bl,bu);
if(ar[1]-ar[0]>S/10n**27n||br[1]-br[0]>S/10n**27n)throw "root refinement insufficient";
const a=mul(ar,ar),b=mul(br,br),Delta=sub(b,a), DD=sub(Delta,rat(5));
const A=div1(F(4,a)),B=div1(F(6,b)),A1=at1(A),B1=at1(B);
const AB=prod(A,B),A2B=prod(A,AB),C0=scale(power(A,2),mul(B1,B1)),E=prod(s,scale(power(B,2),mul(A1,A1)));
const P0=minus(C0,E),P2=div1(div1(P0));
const H=div1(plus(AB,scale(prod(s,minus(prod(dp(B),A),prod(dp(A),B))),2)));
const o=minus(one,s),Zeta=scale(prod(s,minus(A,prod(o,dp(A)))),2);
const th=rat(57,125);
function G(l){let f=F(2*l+4,a);let N=scale(prod(H,plus(prod(prod(o,A),plus(scale(f,l),scale(prod(s,dp(f)),2))),prod(Zeta,f))),2);
let D=prod(A2B,f);return{f,N,D}}
verify("A>0",A);verify("B>0",B);verify("η/(1-s)>0",H);verify("p/(1-s)^2≥3/4",minus(P2,scale(C0,rat(3,4))));
for(let l of [1,2,3]){let {f,N,D}=G(l);verify("F_l positive "+l,f);let x=minus(N,scale(D,rat(2*l)));verify("Gamma "+l,divs(x,1));}
function hardy(l,k){return plus(plus(prod(prod(P2,minus(minus(prod(minus(C(l*(l+4)),scale(s,a)),power(o,2)),scale(prod(s,o),6)),scale(power(s,2),3))),A2B),scale(prod(prod(E,H),Zeta),2)),plus(scale(prod(E,A2B),mul(rat(-2),k)),scale(prod(prod(prod(E,H),s),A),2)))}
{let {f,N,D}=G(4);verify("F4 positive",f);verify("Gamma4>6.2",minus(N,scale(D,rat(31,5))));}verify("F Hardy 10",hardy(10,rat(17,5)));
const {f,N,D}=G(1),t=scale(power(s,5),rat(39,25));
const negv=prod(prod(plus(P0,scale(C0,th)),plus(prod(plus(scale(f,16),scale(prod(s,dp(f)),4)),t),prod(f,power(t,2)))),A2B);
const posv=prod(E,plus(minus(N,scale(D,2)),scale(prod(prod(prod(prod(o,H),t),A),f),2)));
verify("V1",divs(minus(posv,negv),2));
verify("high angular residual",divs(minus(plus(scale(prod(prod(E,H),Zeta),2),scale(prod(E,A2B),8)),scale(prod(prod(C0,A2B),s),mul(th,a))),1));

const KN0=hardy(5,rat(3,100));verify("k Hardy positive minimum 5",KN0);
const KD=scale(prod(E,A2B),2);
for(let l=5;l<50;l++){
 let {f,N,D}=G(l);
 let KN=plus(KN0,scale(prod(P0,A2B),l*(l+4)-45));
 let m=Math.max(2,Math.floor((7*l+10)/20)),T=plus(scale(s,rat(l,10)),scale(power(s,m),rat(9*l,10)));
 let p1=prod(plus(P0,scale(C0,th)),prod(A2B,plus(prod(f,minus(plus(scale(T,4+2*l),scale(prod(s,dp(T)),2)),power(T,2))),scale(prod(prod(s,dp(f)),T),4))));
 let p2=prod(E,minus(N,scale(prod(prod(prod(prod(o,H),T),A),f),2)));
 let Q=plus(p1,p2),ED=prod(E,D);
 verify("f positive "+l,f);if(at1(plus(f,dp(f)))[0]<=0n)throw "slope failure "+l;
 verify("V cap l "+l,divs(minus(Q,scale(ED,2*l)),1));
 verify("V uncapped "+l,divs(minus(prod(plus(Q,scale(ED,8)),KN),scale(prod(ED,KD),2*l*(l+4))),1));
}
// Exterior spline
const kappalo=sub(div(Delta,th),a)[0];
function ext(name,gam,required){
const B0=rat(11,5),A0=rat(5,2),R=rat(8),tailead=sub([kappalo,kappalo],mul(B0,B0));if(tailead[0]<=0n)throw "negative tail lead";
let tail=add(mul(tailead,rat(64)),sub(rat(15,4),gam));if(tail[0]<=0n)throw "tail sign";
let k=add(A0,mul(B0,R))[0];
for(let j=8000;j>1000;j--){let rl=rat(j-1,1000),ki=[k,k];let fmax=sub(div(add(sub(gam,mul(rat(4),ki)),mul(ki,ki)),rl),mul([kappalo,kappalo],rl))[1];
let m=fmax>0n?fmax:0n;let kl=k-cei(m,1000n);
if(kl<rat(2)[1])throw "outside comparison nonmonotone";
k=kl;}
if(k<=required[1])throw "outside trace insufficient";
text({outside:name,k1:Number(k)/Number(S),tail:num(tail),required:num(required)});
}
ext("V",sub(div(rat(7),th),rat(5)),rat(86,25));
ext("J",div(rat(5),th),rat(1));

function assertPos(name,x){if(x[0]<=0n)throw "constant failed "+name; }
assertPos("D−9.3",sub(DD,rat(93,10)));assertPos("Delta−theta*a",sub(Delta,mul(th,a)));
for(let [l,k] of [[1,rat(1)],[2,rat(2)],[3,rat(3)],[4,rat(31,10)]]){let c=l*(l+4);if(l>1)assertPos("low compare "+l,sub(mul(th,rat(c-5)),mul(rat(2),sub(div(rat(c),k),rat(5)))));}
const Ni=sub(rat(10,17),th),Bi=sub(th,rat(4,11)),Bo=sub(th,rat(40,93));
assertPos("N<2/15",sub(rat(2,15),Ni));assertPos("inner trace",sub(mul(th,Bi),rat(1,25)));assertPos("inner tanh",sub(div(Bi,th),rat(9,64)));assertPos("outer trace",sub(mul(th,Bo),rat(1,100)));
function ipow(x,n){let v=ONE;while(n--)v=mul(v,x);return v}
assertPos("inner trace final",sub(mul(ipow(rat(89,100),5),rat(9,50)),rat(1,10)));
assertPos("negative region r>.97",sub(mul(rat(3,4),ipow(sub(ONE,ipow(rat(97,100),2)),2)),rat(21,12800)));
assertPos("negative layer h√c<5/4",sub(rat(25,16),div(mul(rat(21,5),rat(2700,2560)),mul(rat(3,4),ipow(rat(197,100),2)))));
assertPos("inner band r>.89",sub(mul(rat(2700),ipow(rat(11,100),2)),rat(441,16)));
assertPos("whole negative band r>.97",sub(mul(rat(2700),ipow(rat(3,100),2)),rat(25,16)));
assertPos("negative derivative",sub(mul(th,ipow(rat(97,100),5)),rat(5,24)));
assertPos("medium interface",sub(mul(rat(3),th),mul(rat(4),mul(th,th))));
if(50n*11n*38n**9n>=37n**11n)throw "tail ratio failure";
text({a:num(a),b:num(b),D:num(DD),kappalo:Number(kappalo)/Number(S),A1:num(A1),B1:num(B1),root_scaled65:[ar.map(String),br.map(String)],constants:"PASS",status:"PASS"});

