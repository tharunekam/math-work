'use strict';
const n=11,full=(1<<n)-1,pop=m=>{let k=0;for(;m;m&=m-1)k++;return k;};
const bits=m=>Array.from({length:n},(_,j)=>j).filter(j=>m>>j&1);
const D=Array.from({length:n},(_,i)=>(1<<i)|(1<<((i+5)%n)));
const H=Array.from({length:n},(_,i)=>(1<<i)|(1<<((i+4)%n)));
const dadj=Array(n).fill(0);
for(const e of D){const[a,b]=bits(e);dadj[a]|=1<<b;dadj[b]|=1<<a;}
function candidates(h,onModel,adjacentOnly=false){
 const old=H.filter((e,i)=>h>>i&1),ne=old.length;
 const all=D.concat(old);
 const independent=Array.from({length:full},(_,m)=>m+1).filter(m=>pop(m)>1&&!all.some(e=>(e&m)===e));
 const covers=Array.from({length:full+1},(_,m)=>m).filter(m=>pop(m)<=5&&old.every(e=>e&m));
 const cuts=all.map(e=>{const[a,b]=bits(e);let inside=0;for(let j=a+1;j<b;j++)inside|=1<<j;return {inside,eligible:full&~(e|dadj[a]|dadj[b])};});
 const possible=m=>cuts.every(({inside,eligible})=>!(m&inside&eligible)||!(m&~inside&eligible));
 const counts={h,raw:0,unionCover:0,penultimateCover:0,models:0},sample=[];
 function check(row){
  counts.raw++;
  if(independent.some(t=>row.reduce((k,w)=>k+Number((w&t)!==0),0)<pop(t)-1)){counts.unionCover++;return;}
  if(covers.some(c=>pop(c)+row.reduce((k,w)=>k+Number((w&~c)!==0),0)<=5)){counts.penultimateCover++;return;}
  counts.models++;if(sample.length<2)sample.push(row.slice());if(onModel)onModel(row);
 }
 const inactive=[0,...Array.from({length:n},(_,i)=>1<<i),...all];
 for(const I of inactive){
  const active=bits(full^I),pairs=[];
  for(let j=0;j<active.length;j++){
   const a=active[j],b=active[(j+1)%active.length],gap=(b-a+n)%n;
   if(gap<=(adjacentOnly?1:2)){const m=(1<<a)|(1<<b);if(possible(m))pairs.push(m);}
  }
  for(let chosen=0;chosen<2**pairs.length;chosen++){
   const k=pop(chosen),singles=20-ne-2*k,z=8-k-singles;
   if(singles<0||z<0)continue;
   const row=pairs.filter((_,j)=>chosen>>j&1),covered=row.reduce((a,b)=>a|b,0),missing=active.filter(v=>!(covered>>v&1));
   if(missing.length>singles)continue;
   row.push(...missing.map(v=>1<<v));
   const remaining=singles-missing.length;
   function add(from,left){
    if(!left){check([...row,...Array(z).fill(0)].sort((a,b)=>a-b));return;}
    for(let j=from;j<active.length;j++){row.push(1<<active[j]);add(j,left-1);row.pop();}
   }
   add(0,remaining);
  }
 }
 if(counts.raw!==counts.unionCover+counts.penultimateCover+counts.models)throw Error('count mismatch');
 return {counts,sample};
}
module.exports={D,H,candidates};
