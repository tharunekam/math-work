import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {loadWindow} from "./verify-weight12-full-window.mjs";
import {restrict,optimizer} from "./optimize-weighted-groups.mjs";
import {certifiedCapacity} from "./integer-complement-capacity.mjs";

function modelWithRepeatedColumns(V,model) {
  const M=new Map(),counts=new Map(),byModulus=new Map();
  for(const p of model.keys){
    const count=(counts.get(p)??0)+1;counts.set(p,count);
    let c=byModulus.get(p);
    if(!c){
      const modulus=BigInt(p),tags=new Map(),L=new Uint16Array(V.length);
      for(let i=0;i<V.length;i++){const x=V[i]%modulus;if(!tags.has(x))tags.set(x,tags.size);L[i]=tags.get(x);}
      c={q:p,L,width:tags.size,tags};byModulus.set(p,c);
    }
    M.set(count===1?p:p+"#"+count,c);
  }
  return {M,V,free:model.free};
}

const packet=JSON.parse(readFileSync(process.argv[2],"utf8")),dataset=loadWindow(packet.parity,320,164);
const A=modelWithRepeatedColumns(dataset.V,dataset.models[packet.M]),base=[3,5,7].filter(p=>A.M.has(String(p)));
const extra=[11,13,17,19,23,29,31].filter(p=>A.M.has(String(p)));
let separatingLeaves=0,exactFingerprints=0;
for(const branch of packet.results) {
  let i=branch.index;const prefix={};
  assert(i>=packet.first&&i<packet.end);
  for(const p of [...base].reverse()){prefix[p]=i%p;i=Math.floor(i/p);}
  assert.equal(i,0);const tree={};
  for(const row of branch.leaves){
    for(const [p,r] of Object.entries(prefix))assert.equal(row.fixed[p],r);
    let node=tree,z=0;
    while(z<extra.length&&Object.hasOwn(row.fixed,extra[z])){
      assert(!node.leaf);const p=extra[z++],a=row.fixed[p];assert(Number.isInteger(a)&&a>=0&&a<p);node=node[a]??={};
    }
    assert.equal(Object.keys(row.fixed).length,base.length+z);assert.equal(Object.keys(node).length,0);node.leaf=true;
    const m=restrict(A,row.fixed),o=optimizer(m,{rounds:packet.rounds,groupLimit:packet.groupLimit,noavg:true});
    const result=certifiedCapacity(m,o.H,packet.groupLimit);assert.equal(result.total,o.total);assert.equal(result.capacity,o.capacity);
    let hash=2166136261,hi=0;for(const w of o.H){hash=Math.imul(hash^w,16777619)>>>0;hi=Math.max(hi,w);}
    if(hash===row.hash&&result.total===row.total&&result.capacity===row.capacity&&hi===row.maxWeight)exactFingerprints++;
    if(row.min>0){assert(result.capacity<result.total);separatingLeaves++;}
    else assert(!branch.resolved);
  }
  function exhaustive(node,z){if(node.leaf)return;const p=extra[z];assert(p&&Object.keys(node).length===p);for(let a=0;a<p;a++)exhaustive(node[a],z+1);}
  if(branch.resolved)exhaustive(tree,0);
}
console.log(JSON.stringify({parity:packet.parity,M:packet.M,verifiedSeparatingLeaves:separatingLeaves,exactFingerprints}));
