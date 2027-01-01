const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const frac=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
const ceilDiv=(a,b)=>(a+b-1n)/b;
const abs=a=>a<0n?-a:a;
function enumerate(start,alpha,cap){
 const seen=new Map(), edges=[], terminals=[];
 function rec(G){
  const [A,B]=G.z,J=G.j,D0=G.D;
  const key=[J,G.M,A,B,D0].join(",");
  if(seen.has(key))return;
  seen.set(key,G);
  const C=cap-D0;
  function submit(q,K,nu,h,n,eps,side){
   if(gcd(K,nu)!==1n)return;
   const gn=B*K*q-eps*A*q;
   if(gn<=0n||gn%B!==0n)return;
   const gam=gn/B, i=J/q;
   if(i%alpha!==0n)return;
   let a;
   if(!side){a=q*nu}
   else if(eps===nu){a=q+nu*n;if(n<=0n)return}
   else{a=(q+n)*nu+h;if(K*h>=gam||h<0n||n<0n||h+n===0n)return}
   if(K*a%gam!==0n)return;
   const b=K*a/gam;
   if(b<2n||(nu>1n&&b%nu!==1n)||gcd(a,b)<2n)return;
   if(side&&gam<=K)return;
   const rmax=(gam-1n)/K;
   if(side&&rmax<1n)return;
   let nr=eps===nu?1n:nu;
   if(side){nr+=eps===nu?nu*ceilDiv(n,rmax):(h>0n?1n:0n)+nu*ceilDiv(n,rmax)}
   if(nu>1n&&eps!==nu&&h===0n)nr+=1n;
   if(b<nr)return;
   const dn=i*(K*a-gam);
   if(dn%nu!==0n)return;
   const D=dn/nu;
   if(D>cap||D<=D0)return;
   const j=i*a,z=frac(D,j);
   const E={j,M:gcd(a,b),z,D,a,b,K,nu,q,i,gam,h,n,eps,side,from:key};
   edges.push(E);
   if(z[0]<z[1]&&K<=nu&&j>D&&(j-D)%alpha===0n)terminals.push(E);
   rec(E);
  }
  for(let q=2n;q<=G.M;q++)if(G.M%q===0n&&J%q===0n){
   const i=J/q;
   // (1) No side: e=1.
   for(let nu=2n;nu*D0<=cap;nu++){
    const b=1n+nu;if(A*b%B===0n)submit(q,A*b/B,nu,0n,0n,1n,false);
   }
   // (1) No side: e>1, L divides A.
   for(let L=2n;L<=A;L++)if(A%L===0n){
    for(let nu=2n;nu<=L-1n;nu++)if((L-1n)%nu===0n){
     const e=1n+(L-1n)/nu,b=1n+e*nu;
     if(A*b%(B*L)===0n)submit(q,A*b/(B*L),nu,0n,0n,1n,false);
    }
   }
   // (2) Side, nu=1 or descending zero root.
   for(let K=1n;K*i<=C;K++)
    for(let nu=1n;A*q*nu<=B*K*(q-1n);nu++)
     for(let n=1n;n*K*i<=C;n++)submit(q,K,nu,0n,n,nu,true);
   // (3) Side, nonzero descending direction and nu>=2.
   for(let K=1n;B*q*K*i<=2n*B*C+A*q*i;K++){
    const gn=q*(B*K-A);if(gn<=0n||gn%B!==0n)continue;
    const gam=gn/B;
    for(let h=0n;h<q;h++)for(let n=0n;n*K*i<=C;n++)if(h+n>0n){
     const rhs=K*h-gam;if(rhs===0n)continue;
     for(let nu=2n;nu<=abs(rhs);nu++)if(rhs%nu===0n)submit(q,K,nu,h,n,1n,true);
    }
   }
  }
 }
 rec(start);
 return {nodes:seen.size,edgeCount:edges.length,terminals,
   allNodes:[...seen.values()].sort((a,b)=>a.D<b.D?-1:a.D>b.D?1:0)};
}
const U=enumerate({j:6n,M:3n,z:[7n,3n],D:14n},2n,48n);
const V=enumerate({j:9n,M:3n,z:[5n,3n],D:15n},3n,36n);
const W=enumerate({j:9n,M:3n,z:[4n,3n],D:12n},3n,18n);
function simple(x){return {nodes:x.nodes,edgeCount:x.edgeCount,
  allStates:x.allNodes.map(v=>[v.j,v.M,v.z.join("/"),v.D]),
  terminals:x.terminals.map(v=>[v.j,v.j-v.D,v.K,v.nu,v.q,v.gam,v.a,v.b])}}
const output=JSON.stringify({U:simple(U),V:simple(V),W:simple(W)},(k,v)=>typeof v==="bigint"?v.toString():v,2);
console.log(output);