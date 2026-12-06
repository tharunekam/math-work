'use strict';
// Exact positive search in (1+X)(1+s X^3) and five free signing rows.
// Derivative logarithms compute the next coefficient without multiplying
// every partial product. Numbers stay integral by the stated uniform bound.
function reduced(geo,N,budget,stem=[],capture=true){
 if(geo.length!==4||geo.some(s=>![-1,1].includes(s))||!Number.isSafeInteger(N)||N<0||N>190)throw Error('range');
 const ws=[5,6,7,8,9], rows=ws.map(k=>new Float64Array(Math.floor(N/k)+1)),
       logs=ws.map(k=>new Float64Array(Math.floor(N/k)+1));
 for(const r of rows)r[0]=1;
 let bound=0;for(let n=1;n<=N;n++){bound+=10;for(const k of ws)if(n%k===0)bound+=k*(2**(n/k)-1);}
 if(bound*2>Number.MAX_SAFE_INTEGER)throw Error('coefficient bound');
 const series=new Float64Array(N+1),allLog=new Float64Array(N+1);
 series[0]=1;
 const active=Array.from({length:N+1},(_,n)=>ws.flatMap((w,i)=>n%w===0?[i]:[]));
 let visits=0,best=0,bestRows=null,done=true,completeAt=Array(N+1).fill(0);
 function go(n){
   if(n>N)return;
   if(visits>=budget){done=false;return;}
   visits++;
   let sum=0;for(let j=1;j<n;++j)sum+=allLog[j]*series[n-j];
   let fixed=0;for(let k=1;k<=4;k++)if(n%k===0)fixed+=k*((n/k)%2?geo[k-1]:1);
   const ti=active[n];const offsets=ti.map(i=>{
     const t=n/ws[i];let v=0;for(let j=1;j<t;++j)v-=rows[i][j]*logs[i][t-j];return v;
   });
   for(let mask=0;mask<2**ti.length;mask++){
     if(stem[n]!==undefined && mask!==stem[n])continue;
     let ln=fixed;
     for(let bit=0;bit<ti.length;bit++){
       const i=ti[bit],k=ws[i],t=n/k,a=1-2*((mask>>bit)&1);
       rows[i][t]=a;logs[i][t]=offsets[bit]+t*a;ln+=k*logs[i][t];
     }
     const y=(sum+ln)/n;
     if(!Number.isSafeInteger(y))throw Error('log integrality');
     if(Math.abs(y)>1)continue;
     completeAt[n]++;allLog[n]=ln;series[n]=y;
     if(n>best){best=n;if(capture)bestRows=rows.map((r,i)=>Array.from(r.slice(0,Math.floor(n/ws[i])+1)));}
     go(n+1);
     if(!done||best>=N)return;
   }
 }
 go(1);return {geo,N,best,visits,complete:done,bestRows,completeAt};
}


function checkLowFour(geo,N=25){
 const ws=[5,6,7,8,9];const rows=ws.map(k=>{const a=Array(Math.floor(N/k)+1).fill(0n);a[0]=1n;return a;});
 const known=geo.map((s,i)=>Array.from({length:Math.floor(N/(i+1))+1},(_,n)=>BigInt(n%2?s:1)));
 let best=0, nodes=0;
 function visit(n){
   nodes++;const indices=ws.flatMap((k,i)=>n%k===0?[i]:[]);
   for(let mask=0;mask<2**indices.length;mask++){
     indices.forEach((j,t)=>{rows[j][n/ws[j]]=BigInt(1-2*((mask>>t)&1));});
     let a=Array(n+1).fill(0n);a[0]=1n;
     [...known,...rows].forEach((r,i)=>{
       const b=Array(n+1).fill(0n);
       for(let t=0;t*(i+1)<=n;t++)for(let j=t*(i+1);j<=n;j++)
         b[j]+=a[j-t*(i+1)]*r[t];
       a=b;
     });
     if(a[n]>=-1n&&a[n]<=1n){best=Math.max(best,n);if(n<N)visit(n+1);}
   }
 }
 visit(1);return {geo,best,nodes};
}
const rows=Array.from({length:8},(_,i)=>[1,...Array.from({length:3},(_,j)=>1-2*((i>>j)&1))]);
const receipt=rows.map(geo=>{const a=reduced(geo,25,1000000),b=checkLowFour(geo);if(!a.complete||a.best!==b.best||a.visits!==b.nodes)throw Error('independent mismatch');return {signs:geo,flat_through:b.best,visited:b.nodes,witness_free_rows:a.bestRows};});
console.log(JSON.stringify(receipt,null,2));
