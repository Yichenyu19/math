'use strict';
const report=x=>console.log(JSON.stringify(x));

const K=100, top=221;
const abs=t=>t<0n?-t:t;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function rat(a,b){let D=gcd(a,b);return[a/D,b/D];}
function sub([a,b],[c,d]){let h=gcd(b,d), f=b/h,m=d/h;return rat(a*m-f*c,b*m);}
function times([a,b],[c,d],s){let h=gcd(a,d),g=gcd(c,b);return rat((a/h)*(c/g)*s,(b/g)*(d/h));}
let C=[[1n]],fac=[1n];for(let n=1;n<=top;n++){C.push(Array.from({length:n+1},(_,j)=>(C[n-1][j-1]??0n)+(C[n-1][j]??0n)));fac.push(fac[n-1]*BigInt(n));}
let S=[1n,...Array(K).fill(0n)], witness=Array(K+1).fill(0);
for(let m=1;m<=20;m++){
S=S.map((_,k)=>{let t=0n;for(let j=0;j<=k;j++)t+=(j%2?-1n:1n)*C[2*k+m][2*j+1]*S[k-j];return t;});
let n=m+1, U=[[1n,1n]], A=[[0n,1n]],r=1n;
for(let k=1;k<=K;k++){r*=2n*BigInt(n+2*(k-1));U.push(rat(r*fac[k]*S[k],fac[2*k+m]));let a=U[k];for(let j=1;j<k;j++)a=sub(a,times(A[j],U[k-j],C[k-1][j-1]));A.push(a);if(!witness[k]&&(k%2?a[0]<0n:a[0]>0n))witness[k]=n;}
if(witness.slice(1).every(x=>x))break;
}
if(!witness.slice(1).every(x=>x))throw Error('missing '+witness.flatMap((n,k)=>k&&!n?[k]:[]));
report(witness.slice(1));