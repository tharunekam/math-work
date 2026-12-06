"use strict";
const {quotientPeriod}=require('./quotient-period');
// Enumerate reachable binary transition graphs with a distinguished state 0.
// A new state receives the next unused number at its first BFS encounter.
function graphs(size,emit){
 const transition=new Int8Array(size*2);
 function extend(pos,seen){
  if(pos===2*size){if(seen===size)emit(transition);return;}
  if((pos>>1)>=seen)return;
  for(let t=0;t<seen;t++){transition[pos]=t;extend(pos+1,seen);}
  if(seen<size){transition[pos]=seen;extend(pos+1,seen+1);}
 }
 extend(0,1);
}
function sieve(size,mode,options={}){
 const {N=139,stop=20,shard=0,shards=1,gate=41}=options;
 let rawGraphs=0,graphsUsed=0,labels=0,gatePass=0,deepest=0,visits=0;
 const early=new Map(),late=new Map(),hits=[];
 graphs(size,T=>{
  const id=rawGraphs++;if(id%shards!==shard)return;graphsUsed++;
  const states=new Uint8Array(N+1);
  if(mode==='MSD'){
   states[1]=0;for(let n=2;n<=N;n++)states[n]=T[2*states[n>>1]+(n&1)];
  }else if(mode==='LSD'){
   for(let n=1;n<=N;n++){let k=n,a=0;while(k){a=T[2*a+(k&1)];k>>=1;}states[n]=a;}
  }else throw Error('invalid reading order');
  for(let mask=0;mask<2**size;mask++){
   labels++;let s='';for(let n=1;n<=gate;n++)s+=(mask>>states[n])&1?'-':'+';
   let score=early.get(s);
   if(score===undefined){const t=quotientPeriod({period:N+1,phase:1,N:gate,initial:s,cap:100000,stop:1});if(!t.complete&&!t.hits.length)throw Error('early cap');score=t.hits.length?gate:t.counts.findLastIndex(Number);early.set(s,score);visits+=t.visits;}
   deepest=Math.max(deepest,score);if(score<gate)continue;gatePass++;
   for(let n=gate+1;n<=N;n++)s+=(mask>>states[n])&1?'-':'+';
   let deep=late.get(s);if(deep===undefined){const t=quotientPeriod({period:N+1,phase:1,N,initial:s,cap:300000,stop:1});if(!t.complete&&!t.hits.length)throw Error('late cap');deep=t.hits.length?N:t.counts.findLastIndex(Number);late.set(s,deep);visits+=t.visits;}
   deepest=Math.max(deepest,deep);if(deep===N&&hits.length<stop)hits.push({id,transition:Array.from(T),mask,first:s});
  }
 });
 return {size,mode,N,shard,shards,rawGraphs,graphsUsed,labels,gate,gatePass,uniqueEarly:early.size,uniqueLate:late.size,deepest,visits,hits};
}
module.exports={graphs,sieve};