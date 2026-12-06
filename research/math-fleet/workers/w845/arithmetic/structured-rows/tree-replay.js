'use strict';
const {profiles}=require('./tree-profiles.js');
const {bounded}=require('./tree-bounded-cost.js');
const {linear}=require('./tree-mod4-linear.js');
const {certifies}=require('./tree-mod4-verify.js');
function key(f,N){return f.filter(([w])=>w<=N).map(([w,l])=>[w,Math.min(l,1+Math.floor(N/w))].join(',')).join(';');}
function run(output=console.log){
 const stages=[],costStages=[];let previous=null,last=0;
 for(const N of [225,600,1400,2800,5300]){
  const all=profiles(N,10080).filter(x=>!previous||previous.has(key(x.f,last))),live=[],s={N,profiles:all.length,trees:0,survivors:0,proofs:0,lastFailure:0};
  for(const x of all){s.trees+=x.count;const r=linear(x.f,N);if(r.contradiction){
    const p=linear(x.f,r.contradiction,true);if(!certifies(x.f,p.contradiction,p.degrees))throw Error('invalid witness: '+x.t);
    s.proofs++;s.lastFailure=Math.max(s.lastFailure,r.contradiction);
   }else{live.push(x);s.survivors+=x.count;}
  }stages.push(s);output(s);last=N;previous=new Set(live.map(x=>key(x.f,N)));
 }
 if(stages[0].trees!==18765||stages.at(-1).survivors!==0)throw Error('minimum-period count');
 let rest=bounded(140);const total=rest.reduce((s,x)=>s+x.count,0);
 for(const N of [120,250]){
  const live=[],cache=new Map(),s={N,profiles:rest.length,trees:0,survivors:0,proofs:0,lastFailure:0};
  for(const x of rest){s.trees+=x.count;const k=key(x.f,N);let n=cache.get(k);
   if(n===undefined){const r=linear(x.f,N);n=r.contradiction||0;if(n){
     const p=linear(x.f,n,true);if(!certifies(x.f,n,p.degrees))throw Error('invalid witness: '+x.t);
     s.proofs++;
    }cache.set(k,n);}
   if(n)s.lastFailure=Math.max(s.lastFailure,n);else{live.push(x);s.survivors+=x.count;}
  }rest=live;costStages.push(s);output(s);
 }
 if(total!==15949||rest.length)throw Error('bounded-cost count');
 return {stages,costStages};
}
module.exports={run};
if(require.main===module)run();