// Private MFX d5 PPW exact radial and exterior comparison certificate
// Node >=18. All proof decisions use BigInt interval/rational arithmetic; floats diagnostic only.
const text=console.log;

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
function P(c,e=Array(M+1).fill(Z)){return {c,e}}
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

const al=dec("4.4934094579090641752"),au=dec("4.4934094579090641754"),bl=dec("5.7634591968945497913"),bu=dec("5.7634591968945497915");
const a=mul([al[0],au[1]],[al[0],au[1]]),b=mul([bl[0],bu[1]],[bl[0],bu[1]]),Delta=sub(b,a);
// n2 is twice the Bessel order; all n2>=3. z<34, use 9^k/(k!)² majorant.
function F(n2,z){let t=ONE,c=[t];for(let k=1;k<=55;k++){t=div(mul(neg(z),t),rat(2*k*(n2+2*k)));c.push(t)}
return P(c,Array(M+1).fill(rat(1n,10n**64n)))}
let fact=1n;for(let i=1n;i<=56n;i++)fact*=i;
if(100n*9n**56n*57n**9n*(10n**64n)>=99n*fact*fact)throw "tail bound failure";
for(let [n2,xl,xu] of [[3,al,au],[5,bl,bu]]){let fl=at1(F(n2,mul(xl,xl))),fu=at1(F(n2,mul(xu,xu)));if(fl[0]<=0n||fu[1]>=0n)throw "root bracket failure "+n2+" "+JSON.stringify([num(fl),num(fu)]);text({root:n2,fl:num(fl),fu:num(fu)})}
const A=div1(F(3,a)),B=div1(F(5,b)),A1=at1(A),B1=at1(B);
const AB=prod(A,B),A2B=prod(A,AB),C0=scale(power(A,2),mul(B1,B1)),E=prod(s,scale(power(B,2),mul(A1,A1)));
const P0=minus(C0,E),P2=div1(div1(P0));
const H=div1(plus(AB,scale(prod(s,minus(prod(dp(B),A),prod(dp(A),B))),2)));
const o=minus(one,s),Zeta=scale(prod(s,minus(A,prod(o,dp(A)))),2);
function G(l){let f=F(2*l+3,a);let N=scale(prod(H,plus(prod(prod(o,A),plus(scale(f,l),scale(prod(s,dp(f)),2))),prod(Zeta,f))),2);
let D=prod(A2B,f);return{f,N,D}}
verify("A>0",A);verify("B>0",B);verify("η/(1-s)>0",H);verify("p/(1-s)^2≥2/3",minus(P2,scale(C0,rat(2,3))));
for(let l of [1,2,3]){let {f,N,D}=G(l);verify("F_l positive "+l,f);let x=minus(N,scale(D,rat(2*l)));verify("Gamma "+l,divs(x,1));}
function hardy(l,k){return plus(plus(prod(prod(P2,minus(minus(prod(minus(C(l*(l+3)),scale(s,a)),power(o,2)),scale(prod(s,o),5)),scale(power(s,2),3))),A2B),scale(prod(prod(E,H),Zeta),2)),plus(scale(prod(E,A2B),mul(rat(-2),k)),scale(prod(prod(prod(E,H),s),A),2)))}
for(let [l,k] of [[7,rat(78,25)],[8,rat(16,5)],[9,rat(327,100)],[10,rat(331,100)]])verify("F Hardy "+l,hardy(l,k));
const {f,N,D}=G(1),t=scale(power(s,4),rat(27,20)),th=rat(14,25);
const negv=prod(prod(plus(P0,scale(C0,th)),plus(prod(plus(scale(f,13),scale(prod(s,dp(f)),4)),t),prod(f,power(t,2)))),A2B);
const posv=prod(E,plus(minus(N,scale(D,2)),scale(prod(prod(prod(prod(o,H),t),A),f),2)));
verify("V1",divs(minus(posv,negv),2));
verify("high angular residual",divs(minus(plus(scale(prod(prod(E,H),Zeta),2),scale(prod(E,A2B),6)),scale(prod(prod(C0,A2B),s),mul(th,a))),1));
// Exterior rational Picone construction. Work with conservative rational constants
// κ²_low, Γ upper exact. Linear k(r) with k_R>=k_L>=1.5,
// f(r,k)=(Γ−3k+k²)/r−κ² r decreases in r and increases in k here.
// Thus m>=f(r_L,k_R) certifies every segment r k' + 3k−k²+κ²r²−Γ>=0.
const kap=div(Delta,th);const kappalo=sub(kap,a)[0];
function ext(name,gam,required){
const B0=rat(17,10),A0=rat(2),R=rat(8),tailead=sub([kappalo,kappalo],mul(B0,B0));if(tailead[0]<=0n)throw "negative tail lead";
let tail=add(mul(tailead,rat(64)),sub(rat(2),gam));if(tail[0]<=0n)throw "tail sign";
let k=add(A0,mul(B0,R))[0];
for(let j=8000;j>1000;j--){let rl=rat(j-1,1000),ki=[k,k];let fmax=sub(div(add(sub(gam,mul(rat(3),ki)),mul(ki,ki)),rl),mul([kappalo,kappalo],rl))[1];
let m=fmax>0n?fmax:0n;let kl=k-cei(m,1000n); // step slope actual >= m by round-down endpoint
if(kl<rat(3,2)[1])throw "outside comparison nonmonotone";
k=kl;
}
if(k<=required[1])throw "outside trace insufficient";
text({outside:name,k1:Number(k)/Number(S),tail:num(tail),required:num(required)});
}
ext("V",sub(div(rat(6),th),rat(4)),rat(53,20));
ext("J",div(rat(4),th),rat(1,2));
text({a:num(a),b:num(b),A1:num(A1),B1:num(B1),status:"PASS"});
