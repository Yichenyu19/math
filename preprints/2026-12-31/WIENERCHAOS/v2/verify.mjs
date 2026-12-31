const Q=10n**24n, N=2n**20n; // fixed point scale
const ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b;
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const abs=x=>x<0n?-x:x;
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function sqrtI(a){if(a<2n)return a;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){let y=(x+a/x)>>1n;if(y>=x)return x;x=y;}}
function sqrtQ(a,up){let n=a*Q,t=sqrtI(n);return t+(up&&t*t<n?1n:0n);}
function expQ(s,up){let a;if(up){a=ceil(Q*Q*N,Q*N+s);}else{a=max(0n,Q-ceil(s,N));}for(let j=0;j<20;j++)a=(up?ceil:floor)(a*a,Q);return a;}
let polys=[[1n],[0n,1n]],fact=[1n,1n];
for(let d=1;d<48;d++){let c=[0n,...polys[d]];for(let k=0;k<polys[d-1].length;k++)c[k]-=BigInt(d)*polys[d-1][k];polys.push(c);fact.push(fact[d]*BigInt(d+1));}
function polyInterval(d,x,y,D){let lo=0n,hi=0n,xk=1n,yk=1n,Dk=1n; for(let k=0;k<=d;k++){let c=polys[d][k];if(c>=0n){lo+=floor(c*xk*Q,Dk);hi+=ceil(c*yk*Q,Dk);}else{lo+=floor(c*yk*Q,Dk);hi+=ceil(c*xk*Q,Dk);}xk*=x;yk*=y;Dk*=D;}return [lo,hi];}
function absoluteInterval(d,x,y,D){let [lo,hi]=polyInterval(d,x,y,D);return [lo<=0n&&hi>=0n?0n:min(abs(lo),abs(hi)),max(abs(lo),abs(hi))];}
function powerQuarter(d,H,p,up){ // normalized |He_d|^(p/4), p=1,2,3,4
let a=(up?ceil:floor)(H*H,Q*fact[d]); // Q-scaled squared norm
if(p===4)return sqrtQ(a,up);
if(p===2)return sqrtQ(sqrtQ(a,up),up);
let t=sqrtQ(sqrtQ(sqrtQ(a,up),up),up);
return p===1?t:(up?ceil:floor)(t*t*t,Q*Q);
}
function fractionCert(D){D=BigInt(D);let targets=[[1,1],[1,2],[1,3],[2,1],[2,2],[2,3],[2,4],[3,2],[3,4],[4,2],[4,4],[5,2],[5,4]];let sums=targets.map(()=>0n);
for(let j=0n;j<8n*D;j++){let x=j,y=j+1n;
let eu=expQ(floor(x*x*Q,2n*D*D),true),el=expQ(ceil(y*y*Q,2n*D*D),false);
for(let i=0;i<targets.length;i++){let [d,p]=targets[i],up=d!==1;
let [lo,hi]=absoluteInterval(d,x,y,D),a=powerQuarter(d,up?hi:lo,p,up);
sums[i]+=(up?ceil:floor)(a*(up?eu:el),Q);}
}
return targets.map(([d,p],i)=>{let up=d!==1,m=(up?ceil:floor)(sums[i]*(up?7980n:7978n),10000n*D);if(up)m+=10n**18n;return [d,p,m];});
}
function evalSign(d,x,D){let a=polys[d][d],t=D;for(let k=d-1;k>=0;k--){a=a*x+polys[d][k]*t;t*=D;}return a>0n?1:a<0n?-1:0;}
function intL1(d){const B=2n**80n,D=100n*B;
let rootIntervals=[],last=evalSign(d,1n,100n),pre=1;
for(let j=2;j<=1500;j++){let cur=evalSign(d,BigInt(j),100n);if(cur===0||last*cur<=0){let l=BigInt(pre)*B,u=BigInt(j)*B,sl=evalSign(d,l,D),su=evalSign(d,u,D);
if(sl===0)rootIntervals.push([l,l]);else if(su===0)rootIntervals.push([u,u]);else if(sl*su<0){while(u-l>1n){let m=(l+u)>>1n,sm=evalSign(d,m,D);if(sm===0){l=m;u=m;break;}if(sm===sl)l=m;else u=m;}rootIntervals.push([l,u]);}}
pre=j;last=cur;}
rootIntervals=rootIntervals.filter((v,i)=>i===0||v[0]>rootIntervals[i-1][1]);if(rootIntervals.length!==Math.floor(d/2))throw Error("root count "+d+" "+rootIntervals.length);
let S=0n;for(let [x,y] of rootIntervals){let [lo,hi]=absoluteInterval(d-1,x,y,D);let eu=expQ(floor(x*x*Q,2n*D*D),true);S+=2n*ceil(hi*eu,Q);}
if(d%2===1)S+=abs(polys[d-1][0])*Q;
let f=sqrtI(fact[d]*Q*Q), U=ceil(S*7980n*Q,10000n*f);return [d,U,rootIntervals.length];}

const l1=Array.from({length:42},(_,i)=>intL1(i+6));
for(const [d,U] of l1)if(U*1000n>=515n*Q)throw Error("L1 bound "+d);
const fr=fractionCert(2000);
const Bnds={"1,1":605,"1,2":675,"1,3":738,"2,1":522,"2,2":574,"2,3":627,"2,4":685,"3,2":521,"3,4":618,"4,2":521,"4,4":618,"5,2":521,"5,4":618};
for(const [d,k,M] of fr){let t=BigInt(Bnds[d+","+k]);let left=M**4n*1000n**BigInt(k),right=Q**4n*t**BigInt(k);if(d===1?left<=right:left>=right)throw Error("fractional bound "+d+","+k);}

console.log("PASS",l1.length,"middle degrees,",fr.length,"fractional bounds");
