const text = x => console.log(JSON.stringify(x));

const I=BigInt;
function key(i,j,k){return i+100*j+10000*k}
function ijk(k){return [k%100,Math.floor(k/100)%100,Math.floor(k/10000)]}
function cst(c){return new Map(c?[[0,I(c)]]:[])}
function variable(i){return new Map([[100**i,1n]])}
function add(...ps){let q=new Map(); for(let p of ps)for(let[k,c]of p){let v=(q.get(k)||0n)+c;if(v)q.set(k,v);else q.delete(k)}return q}
function scale(p,c){c=I(c);return new Map([...p].map(([k,a])=>[k,a*c]).filter(x=>x[1]))}
function mul(p,q){let r=new Map();for(let[k,a]of p)for(let[l,b]of q){let v=(r.get(k+l)||0n)+a*b;if(v)r.set(k+l,v);else r.delete(k+l)}return r}
function pow(p,k){let r=cst(1);for(let i=0;i<k;i++)r=mul(r,p);return r}
function bin(n,k){let x=1n;for(let i=1;i<=k;i++)x=x*I(n+1-i)/I(i);return x}
function fact(n){let x=1n;for(let j=2;j<=n;j++)x*=I(j);return x}
const z=variable(0), l=variable(1), y=variable(2), r=add(l,y,scale(mul(l,y),-1))
function M(x){return [add(scale(x,150),scale(pow(x,3),-50)),add(scale(pow(x,2),200),scale(pow(x,4),-100)),add(scale(x,-27),scale(pow(x,3),304),scale(pow(x,5),-177))]}
let [M0,M1,M2]=M(r).map((p,i)=>add(p,scale(M(l)[i],-1)))
let D=cst(0);for(let k=0;k<=5;k++) D=add(D,scale(pow(z,k),bin(6,k+1)*67n**I(k)*500n**I(5-k)))
const AZ=100n*500n**6n, ZD=scale(mul(z,D),67)
function make(complement){
 let [m0,m1,m2]=[M0,M1,M2].map(p=>complement?add(cst(100),scale(p,-1)):p)
 let d0=add(cst(AZ),mul(ZD,m0)),d2=add(cst(AZ),mul(ZD,m2)),de=mul(d0,d2)
 let a=add(scale(m1,2),scale(m0,-1),scale(m2,-1)),b=add(mul(m1,m1),scale(mul(m0,m2),-1))
 let num=add(scale(mul(D,a),100n*500n**7n),scale(mul(mul(z,mul(D,D)),b),67n*500n))
 return {ineq: complement?add(scale(de,2350),scale(num,2500)):add(mul(add(cst(2350),scale(z,-134)),de),scale(num,-2500)),de}
}
function bernstein(p){
 let ds=[0,0,0];for(let k of p.keys()){let a=ijk(k);ds=ds.map((v,i)=>Math.max(v,a[i]))}
 let [d0,d1,d2]=ds, ls=[d0+1,d1+1,d2+1], stride=[1,ls[0],ls[0]*ls[1]], size=ls[0]*ls[1]*ls[2], ar=Array(size).fill(0n)
 for(let[k,c]of p){let a=ijk(k);ar[a[0]+stride[1]*a[1]+stride[2]*a[2]]=c}
 for(let dim=0;dim<3;dim++){
  let d=ds[dim],s=stride[dim],L=ls[dim],out=Array(size).fill(0n),m=fact(d);
  let conv=Array.from({length:L},(_,j)=>Array.from({length:j+1},(_,k)=>bin(j,k)*(m/bin(d,k))))
  for(let base=0;base<size;base++){let j=Math.floor(base/s)%L;if(j!==0)continue;for(let x=0;x<L;x++){let v=0n;for(let k=0;k<=x;k++)v+=conv[x][k]*ar[base+k*s];out[base+x*s]=v}}
  ar=out
 }
 return {ar,ds,stride,size}
}
function split(B,dim){
 let{ar,ds,stride,size}=B,d=ds[dim],s=stride[dim],L=d+1,left=Array(size).fill(0n),right=Array(size).fill(0n)
 for(let base=0;base<size;base++){if(Math.floor(base/s)%L!==0)continue;let a=Array.from({length:L},(_,i)=>ar[base+i*s]);for(let k=0;k<=d;k++){left[base+k*s]=a[0]*(1n<<I(d-k));right[base+(d-k)*s]=a[a.length-1]*(1n<<I(d-k));a=a.slice(1).map((v,i)=>v+a[i])}}
 return [{...B,ar:left},{...B,ar:right}]
}
function verify(B,maxDepth=30){
 let stack=[[B,0]],nodes=0,leaves=0,depth=0;
 while(stack.length){let [v,k]=stack.pop();nodes++;depth=Math.max(depth,k);if(v.ar.every(x=>x>=0n)){leaves++;continue}if(k>=maxDepth)return{pass:false,nodes,leaves,depth};let dim=k%3;for(let w of split(v,dim))stack.push([w,k+1]);}
 return {pass:true,nodes,leaves,depth}
}
for(let c of [false,true]){let {ineq,de}=make(c);let B=bernstein(ineq),D2=bernstein(de);text({c,degree:B.ds,ineq:verify(B),denominator:verify(D2)});}

