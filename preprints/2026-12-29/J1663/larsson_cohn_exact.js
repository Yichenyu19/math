function replay(){
const M=2000n,B=1000000000000n,K=1000000n,T=10n,NN=Number(M*T);
const cd=(a,b)=> (a+b-1n)/b; // nonnegative
const fact=[1n];for(let d=1;d<=12;d++)fact.push(fact[d-1]*BigInt(d));
function eBounds(i){let u=BigInt(i)**2n,D=128n*M*M;
 function Tay(N){let z=0n; for(let k=0;k<=N;k++){let term=u**BigInt(k)*D**BigInt(N-k)*(fact[N]/fact[k]);z+=(k%2?-term:term)}return [z,D**BigInt(N)*fact[N]]}
 let [a,c]=Tay(11),[b,d]=Tay(12),lo=a*B/c,hi=cd(b*B,d);
 for(let j=0;j<6;j++){lo=lo*lo/B;hi=cd(hi*hi,B)}
 return [lo,hi];
}
function floorRoot8(N){if(N===0n)return 0n;let t=N.toString(2).length, x=1n<<BigInt(Math.ceil(t/8));
 for(;;){let y=(7n*x+N/(x**7n))/8n;if(y>=x){while(x**8n>N)x--;while((x+1n)**8n<=N)x++;return x;}x=y;}
}
function ceilRoot8(N){let x=floorRoot8(N);return x**8n===N?x:x+1n;}
let polys=[[1n],[0n,1n]];for(let d=2;d<=8;d++){let p=[0n,...polys[d-1]];for(let j=0;j<polys[d-2].length;j++)p[j]-=BigInt(d-1)*polys[d-2][j];polys.push(p)}
function abs(x){return x<0n?-x:x;}
function min(a,b){return a<b?a:b;}function max(a,b){return a>b?a:b;}
function horner(d,i){let a=BigInt(i),b=a+1n,lo=1n,hi=1n,den=1n;for(let j=d-1;j>=0;j--){let L=min(lo*a,lo*b),H=max(hi*a,hi*b);den*=M;lo=L+polys[d][j]*den;hi=H+polys[d][j]*den;}return [max(abs(lo),abs(hi)),den];}
let S=Array.from({length:9},()=>Array(4).fill(0n)),Sg=Array(3).fill(0n);
let U=eBounds(0)[1];
for(let i=0;i<NN;i++){
 let [Lnew,Unew]=eBounds(i+1);
 for(let d=2;d<=8;d++){
   let [a,den]=horner(d,i),R=ceilRoot8(cd(a*a*K**8n,den*den*fact[d]));
   let pow=1n;for(let k=0;k<4;k++){pow*=R;S[d][k]+=U*pow;}
 }
 let R=floorRoot8(BigInt(i)**2n*K**8n/(M*M)),pow=1n;
 for(let k=0;k<3;k++){pow*=R;Sg[k]+=Lnew*pow;}
 U=Unew;
}
let upper=[851n,759n,706n,687n],lower=[881n,819n,794n];
for(let d=2;d<=8;d++)for(let k=1;k<=4;k++){let Den=1000n*M*B*K**BigInt(k),Num=798n*S[d][k-1];if((Num*1000000000n+Den)*1000n>=upper[k-1]*Den*1000000000n)throw Error('upper fail '+d+','+k);}
for(let k=1;k<=3;k++){let Den=1000n*M*B*K**BigInt(k),Num=797n*Sg[k-1];if(Num*1000n<=lower[k-1]*Den)throw Error('lower fail '+k);}
let vals=S.slice(2).map(row=>row.map((s,k)=>798*Number(s)/Number(1000n*M*B*K**BigInt(k+1))));
let gl=Sg.map((s,k)=>797*Number(s)/Number(1000n*M*B*K**BigInt(k+1)));
return {vals,gl,sum:S.slice(2).map(row=>row.map(String)),Sg:Sg.map(String)};
}
console.log(replay());
