'use strict';
const {lattice,registry}=require('./physical.cjs');
function markedExchange(words){
 const k=lattice(15),reg=registry(k),b=words.map(s=>Uint8Array.from(s,Number)),adj=[],stats={parents:b.length,nonedges:0,unblocked:0,unique:0,swaps:0,self:0,outside:0};for(const w of b)reg.insert(w);if(reg.words.length!==b.length)throw Error('duplicate seed');
 for(const[id,w]of b.entries()){const targets=new Set;for(let tt=0;tt<w.length;tt++)if(!w[tt]){
  stats.nonedges++;const blockers=k.other[tt].filter(row=>row.every(i=>w[i]));if(!blockers.length){stats.unblocked++;continue;}if(blockers.length!==1)continue;stats.unique++;const marked=(k.triples[tt]&3)===3;
  for(const del of blockers[0])if(((k.triples[del]&3)===3)===marked){stats.swaps++;const v=w.slice();v[tt]=1;v[del]=0;const [fresh,j]=reg.insert(v);if(fresh)stats.outside++;if(j===id)stats.self++;targets.add(j);}
 }adj.push([...targets].sort((x,y)=>x-y));}
 const seen=new Set,components=[];for(const[i,tg]of adj.entries()){for(const j of tg)if(!adj[j]||!adj[j].includes(i))throw Error('asymmetric marked exchange at '+[i,j]);if(seen.has(i))continue;const todo=[i],component=[];seen.add(i);while(todo.length){const v=todo.pop();component.push(v);for(const y of adj[v])if(!seen.has(y)){seen.add(y);todo.push(y);}}components.push(component.sort((a,b)=>a-b));}
 return{stats,adj,components};
}
module.exports={markedExchange};
