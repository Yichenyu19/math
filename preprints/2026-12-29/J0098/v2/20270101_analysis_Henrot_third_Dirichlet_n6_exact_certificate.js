// MFX private: all exact rational arithmetic; Node.js.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function R(a,b=1n){if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}
function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}
function div(a,b){return R(a[0]*b[1],a[1]*b[0])}
function pow(a,k){let x=R(1n);for(let i=0;i<k;i++)x=mul(x,a);return x}
function assert(ok,msg){if(!ok)throw Error(msg);console.log("PASS "+msg);}
function mom(i,j){let a=R(1n);for(let k=1;k<=i;k++)a=mul(a,R(BigInt(k)));for(let k=0;k<j;k++)a=mul(a,R(BigInt(2+k)));for(let k=0;k<i+j;k++)a=div(a,R(BigInt(4+k)));return a}
let P=[[0,0,1000n],[0,1,-1153n],[0,2,565n],[0,3,-151n],[0,4,20n],[1,0,-2311n],[1,1,2295n],[1,2,-917n],[1,3,155n],[2,0,2314n],[2,1,-1847n],[2,2,459n],[3,0,-1232n],[3,1,601n],[4,0,293n]];
let F=[];for(let [i,j,v]of P)F.push([i,j,R(v)],[i+1,j,R(-v)],[i,j+1,R(-v)]);
const diff=(f,s)=>f.filter(v=>v[s]).map(v=>[v[0]-(s==0),v[1]-(s==1),mul(v[2],R(BigInt(v[s])))]);
function inner(p,q,i,j){let a=R(0n);for(let x of p)for(let y of q)a=add(a,mul(mul(x[2],y[2]),mom(x[0]+y[0]+i,x[1]+y[1]+j)));return a}
let X=diff(F,0),Y=diff(F,1),mass=inner(F,F,1,0),E=mul(R(4n),add(mul(R(9n,16n),inner(X,X,2,0)),mul(R(4n,3n),inner(Y,Y,1,1)))),Q=div(E,mass);
assert(Q[0]===3727941649439n&&Q[1]===98229168453n,"exact Rayleigh polynomial quotient");
assert(add(Q,R(-775n,24n))[0]>0n,"radial trial lower than angular trial");
function Bessel(nu,x,M){let s=div(mul(x,x),R(4n)),t=R(1n),z=t;for(let m=1;m<=M;m++){t=div(mul(t,R(-s[0],s[1])),mul(R(BigInt(m)),add(nu,R(BigInt(m)))));z=add(z,t);}return z}
let x=R(1027n,200n),s=div(mul(x,x),R(4n));
assert(add(R(8n),mul(R(-1n),s))[0]>0n,"alternating magnitudes decrease after first term, both orders");
assert(Bessel(R(2n),x,11)[0]>0n,"F_2 endpoint positive lower series");
assert(Bessel(R(3n),x,3)[0]>0n,"F_3 cubic at endpoint positive");
// For b=4 cubic is decreasing, as shown in n4/n5 certificate, and positive throughout.
// Thus F_2 decreasing and positive throughout, certifies first root j_2>5.135.
assert(add(mul(R(3n),pow(x,6)),mul(R(-1n),pow(Q,3)))[0]>0n,"dimension 6 decisive strict inequality");
