function verifyColoredTripleDeck() {
 const p=3,q=5,a=3,b=3,N=p*q*a*b;
 const mod=k=>((k%N)+N)%N;
 const A=[],D=[];
 for(let j=0;j<q;j++)for(let l=0;l<a;l++)A.push(j*N/q+l*b);
 for(let j=0;j<p;j++)for(let l=0;l<a;l++)D.push(j*N/p+l*b);
 const E=[...A,...D.map(x=>mod(x+1))].sort((u,v)=>u-v);
 const F=[...A,...D.map(x=>mod(x+b+1))].sort((u,v)=>u-v);
 function deck(X){
   if(new Set(X).size!==X.length)throw Error("duplicate");
   const T=new Uint16Array(8*N*N);
   for(const x of X)for(const y of X)for(const z of X){
     const c=4*(x%b)+2*(y%b)+(z%b);
     if(c>=8)throw Error("bad residue");
     T[(c*N+mod(y-x))*N+mod(z-x)]++;
   }
   return T;
 }
 const e=deck(E),f=deck(F);
 if(!e.every((x,i)=>x===f[i]))throw Error("colored deck mismatch");
 const equivalent=[];
 for(const s of [-1,1])for(let t=0;t<N;t++){
  const y=E.map(x=>mod(s*x+t)).sort((u,v)=>u-v);
  if(y.every((x,i)=>x===F[i]))equivalent.push([s,t]);
 }
 if(equivalent.length)throw Error("dihedral match");
 return {N,E,F,total:e.reduce((s,x)=>s+x,0),nonzero:e.reduce((s,x)=>s+(x>0),0),
         dihedralMapsTested:2*N,equivalent};
}

module.exports = verifyColoredTripleDeck;
