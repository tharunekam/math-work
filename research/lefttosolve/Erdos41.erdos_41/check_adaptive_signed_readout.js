const {fieldChart}=require('./verify_bose_four_difference_fibres');
function gcd(a,b){return b?gcd(b,a%b):a}
function allOneMode(q){
 const {logs,period}=fieldChart(q,3),row=logs.map(x=>x-Math.min(...logs)),L=Math.max(...row);
 const all=(1<<q)-1, seen=new Uint8Array(1<<q),denBase=L+2;
 const breaks=new Set([1,denBase+2]); // encode 0/1 and 1/2
 for(let i=0;i<q;i++)for(let j=0;j<i;j++){
   const d=Math.abs(row[i]-row[j]);
   for(let k=1;2*k<=d;k++){const s=gcd(d,k);breaks.add((k/s)*denBase+d/s)}
 }
 const cuts=Array.from(breaks,x=>[Math.floor(x/denBase),x%denBase]);
 cuts.sort((a,b)=>a[0]*b[1]-b[0]*a[1]);
 seen[0]=1;seen[all]=1;
 const ids=Array.from({length:q},(_,i)=>i);
 for(let l=1;l<cuts.length;l++){
   const num=cuts[l-1][0]+cuts[l][0],den=cuts[l-1][1]+cuts[l][1];
   const phase=row.map(x=>(x*num)%den);
   ids.sort((a,b)=>phase[a]-phase[b]);
   for(let start=0;start<q;start++){
     let mask=0;for(let len=1;len<q;len++){
       mask|=1<<ids[(start+len-1)%q];seen[mask]=1;
     }
   }
 }
 const reachable=seen.reduce((a,b)=>a+b,0);
 const distance=new Uint8Array(1<<q);for(let i=0;i<=all;i++) distance[i]=seen[i]?0:q+1;
 for(let j=0;j<q;j++)for(let i=0;i<=all;i++)if(!(i&(1<<j))){
   let k=i+(1<<j),a=distance[i],b=distance[k];distance[i]=Math.min(a,b+1);distance[k]=Math.min(b,a+1)
 }
 const histogram={};let far=-1,mask=0;
 for(let i=0;i<=all;i++){
   let count=0;for(let x=i;x;x&=x-1)count++;
   if(count!==Math.floor(q/2))continue;
   histogram[distance[i]]=(histogram[distance[i]]||0)+1;
   if(distance[i]>far){far=distance[i];mask=i}
 }
 const chosen=row.filter((x,i)=>mask&(1<<i)),m=chosen.length;
 const trace=new Map(row.map(x=>[x,0]));for(const a of chosen)for(const b of chosen)for(const c of chosen)
   for(const u of chosen)for(const v of chosen){const x=a+b+c-u-v;if(trace.has(x))trace.set(x,trace.get(x)+1)}
 const height=6*m*m-9*m+4;
 for(let i=0;i<q;i++)if(trace.get(row[i])!==(mask&(1<<i)?height:0))throw Error('quintic readout');
 const place=4*(L+1),B=[1,4,16].map(t=>t*place),C=[64,256,1024,4096].map(t=>t*place);
 const full=[...row,...B,...C],trips=new Set();
 for(let i=0;i<full.length;i++)for(let j=i;j<full.length;j++)for(let k=j;k<full.length;k++){
   const y=full[i]+full[j]+full[k];if(trips.has(y))throw Error('augmented row not B3');trips.add(y);
 }
 const Aset=new Set(full),U=new Set(),h=new Map();
 for(const a of chosen)for(const b of B)for(const c of C){const x=a+b-c;h.set(x,(h.get(x)||0)+1)}
 for(let i=0;i<q;i++)for(const b of B)for(const c of C){
   const x=row[i]+b-c;
   if(U.has(x)||Aset.has(x)||(h.get(x)||0)!==((mask>>i)&1))throw Error('proper off-site readout');
   U.add(x);
 }
 return {q,period,row,augmentedTripleClasses:trips.size,offsiteSignedLocations:U.size,backgroundFibres:B.length*C.length,rationalBreakpoints:cuts.length,attainedOneModeThresholds:reachable,
   balancedMaskDistanceHistogram:histogram,maximumBalancedDistance:far,chosen,traceHeight:height,
   checkedOrderedFiveTuples:m**5};
}
console.log(JSON.stringify([allOneMode(17),allOneMode(19)],null,2));