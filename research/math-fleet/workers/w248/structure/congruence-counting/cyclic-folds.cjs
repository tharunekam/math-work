'use strict';
const {value}=require('./modular-hexagons.cjs');
// Lower bounds for a free coordinate and a cyclic Schreier coordinate.
function lowerBounds(f,g,K){const J=Array.from({length:g[K]+1},(_,i)=>g.findIndex(v=>v>=i)),best=Array(K+1).fill(1e9),arg=Array(K+1),a=[0];let cnt=0;
function walk(total,max,done){const len=a.length-1;
if(total){let cost=done;for(let i=len+1;i<=g[len];i++)cost+=a[J[i]];if(cost<best[total]){best[total]=cost;arg[total]=a.slice(1)}cnt++;}
for(let v=1;v<=Math.min(K-total,max);v++){a.push(v);const i=len+1;walk(total+v,v,done+Math.max(f[v],a[J[i]]));a.pop()}}
walk(0,K,0);return {best,arg,cnt};}
const f=Array.from({length:57},(_,i)=>value(0,i));
const cyclic=f.map((_,i)=>Math.ceil(3*i/2));
const {best,cnt}=lowerBounds(f,cyclic,56);
for(const [num,den,stop]of [[3,1,5],[5,2,10],[2,1,48]]){
  for(let k=1;k<=stop;k++)if(den*best[k]<num*k)throw Error('cyclic bound '+k);
  if(den*best[stop+1]>=num*(stop+1))throw Error('first profile miss');
}
for(const [num,den,stop]of [[3,1,2],[5,2,4],[2,1,8]]){
  for(let k=1;k<=stop;k++)if(den*f[k]<num*k)throw Error('free bound '+k);
}
if(cnt!==3511687||best[48]!==96||best[49]!==97)throw Error('partition replay');
console.log(JSON.stringify({cnt,cyclicLower:best.slice(1),freeEight:f.slice(1,9)}));
