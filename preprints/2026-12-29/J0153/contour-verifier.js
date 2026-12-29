'use strict';
const report=x=>console.log(JSON.stringify(x));

const B=1n<<192n, abs=x=>x<0n?-x:x, mul=(a,b)=>a*b/B, N=80, eta=B/1000000000000n;
const rat=(a,b=1)=>BigInt(a)*B/BigInt(b), max=(a,b)=>a>b?a:b;
let choose=[[1n]];for(let n=1;n<=N;n++)choose.push(Array.from({length:n+1},(_,j)=>(choose[n-1][j-1]??0n)+(choose[n-1][j]??0n)));
let cache=new Map();
function coeff(e){let key=''+e;if(cache.has(key))return cache.get(key);let ep=[B],f=[],g=[];for(let j=1;j<=N;j++)ep.push(mul(ep[j-1],e));
for(let n=0;n<=N;n++){let v=B,d=0n;for(let j=1;j<=n;j++){let C=choose[n][j],den=BigInt(4*j*j-1);v-=C*ep[j]/den;d-=BigInt(j)*C*ep[j-1]/den;}f.push(v);g.push(d);}
let ans=[f,g];cache.set(key,ans);return ans;}
function expNeg(x){let a=B,t=B;for(let j=1;j<=72;j++){t=mul(t,-x)/BigInt(j);a+=t;}return B*B/a;}
function evaluate(e,x,y){let [f,g]=coeff(e),u=f[N],v=0n,du=0n,dv=0n,eu=g[N],ev=0n;for(let j=N-1;j>=0;j--){let d=BigInt(j+2);
[du,dv]=[(-u-mul(x,du)+mul(y,dv))/d,(-v-mul(x,dv)-mul(y,du))/d];
[eu,ev]=[g[j]+(-mul(x,eu)+mul(y,ev))/d,(-mul(x,ev)-mul(y,eu))/d];
[u,v]=[f[j]+(-mul(x,u)+mul(y,v))/d,(-mul(x,v)-mul(y,u))/d];}
if(x<0n){let a=expNeg(x);return [mul(a,u),mul(a,v),mul(a,du+u),mul(a,dv+v),mul(a,eu),mul(a,ev)];}
return [u,v,du,dv,eu,ev];}
function boxCheck(rect,margin){let [lo,hi,perp,isVertical]=rect;let cells=[[rat(-3,8),0n,lo,hi,0]], accepted=0,depth=0,guard=1000000;
while(cells.length){if(guard--<=0)throw Error('guard');let [a,b,c,d,k]=cells.pop();let e=(a+b)/2n,z=(c+d)/2n,de=(b-a)/2n,dz=(d-c)/2n;let [u,v,du,dv,eu,ev]=evaluate(e,isVertical?perp:z,isVertical?z:perp);
let low=max(abs(u),abs(v))-eta;let loss=mul(abs(du)+abs(dv)+2n*eta,dz)+mul(abs(eu)+abs(ev)+2n*eta,de)+4n*mul(dz,dz)+100n*mul(dz,de)+600n*mul(de,de)+eta;
if(low-loss>margin){accepted++;depth=Math.max(depth,k);continue;}
if(k>=28)throw Error('depth exhausted');
if(dz>10n*de){cells.push([a,b,c,z,k+1],[a,b,z,d,k+1]);}
else{cells.push([a,e,c,d,k+1],[e,b,c,d,k+1]);}
}return [accepted,depth];}
function rectCheck(x0,x1,y0,y1,margin){let lines=[[y0,y1,x0,true],[y0,y1,x1,true]];for(let y of [y0,y1]){if(x0<0n&&x1>0n){lines.push([x0,0n,y,false],[0n,x1,y,false]);}else lines.push([x0,x1,y,false]);}
return lines.map((l)=>boxCheck(l,margin));}
const outer=rectCheck(rat(-8),rat(8),rat(-8),rat(8),rat(3,100));
const inner=rectCheck(rat(-1,2),rat(3,4),rat(5),rat(13,2),rat(1,100));
const [u,v,du,dv]= evaluate(rat(-3,8),rat(23,64),rat(361,64));
if(!(abs(u)+abs(v)+2n*eta<rat(3,2500)&&abs(dv)-eta>rat(3,20)))throw Error('endpoint');
// Explicit logarithmic-series Taylor-tail margins used in the receipt:
let fac81=1n;for(let j=2n;j<=81n;j++)fac81*=j;
if(!(4n*17n**81n*10n**18n<3n*fac81))throw Error('H and derivative tail');
let fac73=1n;for(let j=2n;j<=73n;j++)fac73*=j;
if(!(4n*8n**73n*10n**32n<3n*fac73))throw Error('exp tail');
report({outer,inner,endpoint:true,tail:true});
