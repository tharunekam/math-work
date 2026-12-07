'use strict';
const {coefficient}=require('./degree');
function independentTests(){
 let trials=0,checked=0;
 for(let n=4;n<=9;n++)for(let pattern=1;pattern<=3;pattern++){
 const N=BigInt(n),T=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(((i+1)*(j+1)+pattern*(i+j))%7-3))),r=T.map(row=>row.reduce((s,v)=>s+v,0n)),total=r.reduce((s,v)=>s+v,0n),M=T.map((row,i)=>row.map((x,j)=>N*N*x-N*(r[i]+r[j])+total)),den=50n*N**3n;
 const dp=Array.from({length:1<<n},()=>Array(n+1).fill(0n));dp[0][0]=1n;
 for(let mask=0;mask+1<dp.length;mask++){let i=0;for(let z=mask;z;z&=z-1)i++;for(let j=0;j<n;j++)if(!(mask>>j&1)){const to=dp[mask|1<<j];for(let k=0;k<=i;k++){to[k]+=den*dp[mask][k];to[k+1]-=N*M[i][j]*dp[mask][k];}}}
 let factorial=1n;for(let i=1;i<=n;i++)factorial*=BigInt(i);const D=den**N*factorial;
 for(let k=2;k<=Math.min(7,n);k++){const actual=10n**12n*dp.at(-1)[k],q=coefficient(n,k,M,den);if(BigInt(q.lo)*D>actual||BigInt(q.hi)*D<actual||BigInt(q.hi)-BigInt(q.lo)>1n)throw Error('independent normalized permanent coefficient');checked++;}
 trials++;}
 return {orders:[4,9],arbitraryCenteredMatrices:trials,normalizedDegreeChecks:checked};
}
console.log(JSON.stringify(independentTests()));
