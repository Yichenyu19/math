function verifyOddLatitudeFixture() {
 const N=135,p=3,q=5,a=3,b=3; const mod=z=>((z%N)+N)%N;
 // Phi_135(X)=Phi_15(X^9), coefficients for reduction X^72 = ... .
 const top=72, rules=[[63,1],[45,-1],[36,1],[27,-1],[9,1],[0,-1]];
 const M=Array.from({length:N},()=>new Int16Array(top));
 for(let e=0;e<N;e++) {
   if(e<top)M[e][e]=1;
   else for(const [j,val] of rules)for(let h=0;h<top;h++)M[e][h]+=val*M[e-top+j][h];
 }
 const A=[],D=[];
 for(let j=0;j<q;j++)for(let l=0;l<a;l++)A.push(j*N/q+l*b);
 for(let j=0;j<p;j++)for(let l=0;l<a;l++)D.push(j*N/p+l*b);
 const sets=[D.map(u=>mod(u+1)),D.map(u=>mod(u+b+1))];
 const pairs=[]; for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const [k,l]=[0,1,2,3].filter(z=>z!==i&&z!==j);pairs.push([i,j,k,l,(-1)**(i+j+1)]);}
 let out=[];
 for(const B of sets){
  const pts=[];
  // Common factor 65; (s_A,t_A)=(52,39)/65, (s_B,t_B)=(60,25)/65.
  for(const c of [0,1])for(const idx of c?B:A)for(const sig of [-1,1]){
    pts.push({idx,c,sig,H:[52,60][c]*sig,V:[39,25][c]*sig});
  }
  const sums=new Int32Array(top);
  let mixed=0,expected=0;
  for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++)
  for(let k=j+1;k<pts.length;k++)for(let l=k+1;l<pts.length;l++){
   let row=[pts[i],pts[j],pts[k],pts[l]];
   if(row.every(v=>v.c===row[0].c))continue;
   mixed++;
   const target=row[0].c===row[1].c && row[2].c===row[3].c &&
                row[0].idx===row[1].idx && row[2].idx===row[3].idx;
   sums.fill(0);
   for(const [r,s,t,u,sgn] of pairs){
      const [P,Q,R,S]=[row[r],row[s],row[t],row[u]];
      const f=sgn*P.H*Q.H*(R.V-S.V), g=mod(P.idx-Q.idx), h=mod(Q.idx-P.idx);
      if(f)for(let e=0;e<top;e++)sums[e]+=f*(M[g][e]-M[h][e]);
   }
   const planar=sums.every(z=>z===0);
   if(planar!==target)throw Error('wrong mixed coplanarity: '+JSON.stringify(row));
   if(planar)expected++;
  }
  out.push({marks:pts.length,mixedFourSets:mixed,exactlyAntipodalPlanar:expected});
 }
 return out;
}

module.exports = verifyOddLatitudeFixture;
