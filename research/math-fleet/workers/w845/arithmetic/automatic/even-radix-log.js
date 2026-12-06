'use strict';
// Positive construction search in a specified stationary radix. Unknown digit
// signs appear first at degree k*d (1<=d<b); all later row values are fixed
// by a_k(bn+d)=eta[k,d]*a_k(n).
function look(base,N,budget=1000000){
 const weights=Array.from({length:9},(_,i)=>i+1);
 const rows=weights.map(k=>Array(1+Math.floor(N/k)).fill(1));
 const rowLogs=weights.map(k=>Array(1+Math.floor(N/k)).fill(0n));
 const series=Array(N+1).fill(0n), allLog=Array(N+1).fill(0n);series[0]=1n;
 let nodes=0,best=0,top=null,closed=true,count=0;const countAt=Array(N+1).fill(0);
 const picked=weights.map(k=>Array(base).fill(1));
 function go(n){
   if(n>N){count++;return;}
   if(nodes>=budget){closed=false;return;}nodes++;
   let prior=0n;for(let j=1;j<n;j++)prior+=allLog[j]*series[n-j];
   const active=weights.flatMap((k,i)=>n%k===0?[[i,k,n/k]]:[]);
   const unknown=active.filter(([i,k,t])=>t<base);
   const offs=active.map(([i,k,t])=>{let v=0n;
     for(let j=1;j<t;j++)v+=rows[i][j]===1?-rowLogs[i][t-j]:rowLogs[i][t-j];return v;});
   for(let mask=0;mask<(1<<unknown.length);mask++){
     unknown.forEach(([i,k,t],bit)=>{picked[i][t]=1-2*((mask>>bit)&1);});
     let L=0n;
     active.forEach(([i,k,t],u)=>{
       const a=t<base?picked[i][t]:picked[i][t%base]*rows[i][Math.floor(t/base)];
       rows[i][t]=a;rowLogs[i][t]=offs[u]+BigInt(t*a);L+=BigInt(k)*rowLogs[i][t];
     });
     const numerator=L+prior;if(numerator%BigInt(n))throw Error('nonintegral coefficient');
     const y=numerator/BigInt(n);if(y < -1n || y > 1n)continue;
     countAt[n]++;series[n]=y;allLog[n]=L;
     if(n>best){best=n;top=picked.map(r=>r.slice());}
     go(n+1);if(!closed||count)return;
   }
 }
 go(1);return {base,N,nodes,best,closed,count,countAt,top};
}
module.exports={look};
