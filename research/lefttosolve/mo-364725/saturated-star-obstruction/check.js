'use strict';
const assert = require('node:assert/strict');
const key = a => a.slice().sort((x,y)=>x-y).join(',');
const faces = a => a.map((_,i)=>a.filter((_,j)=>i!==j));
function closure(tops) {
  const sets = Array.from({length:4},()=>new Map());
  for(const t of tops) for(let b=1;b<(1<<t.length);b++) {
    const f=t.filter((_,i)=>b>>i&1).sort((x,y)=>x-y);
    sets[f.length-1].set(key(f),f);
  }
  return sets.map(s=>[...s.values()].sort((a,b)=>key(a).localeCompare(key(b),'en')));
}
const walk=[0,1,2,3,0,1,2,3,0,3,2,1,0];
const tops=[];
for(let i=0;i<12;i++) {
  const u=4+i,v=4+(i+1)%12,a=walk[i],b=walk[i+1];
  tops.push([u,v,b],[u,a,b],[16,u,v]);
}
const base=closure(tops);
const baseFaces=base.slice(0,3).flat();
const id=new Map(baseFaces.map((f,i)=>[key(f),i]));
const subdiv=[];
for(const t of base[2]) for(const e of faces(t)) for(const v of e)
  subdiv.push([id.get(key([v])),id.get(key(e)),id.get(key(t))]);
const sd=closure(subdiv), n=baseFaces.length;
const K=closure(subdiv.flatMap(t=>[t.concat(n),t.concat(n+1)]));
const [V,R,M,U]=K;
const index=fs=>new Map(fs.map((f,i)=>[key(f),i]));
const ri=index(R),mi=index(M),ui=index(U);
function boundary(rows,cols){const ids=index(rows);return cols.map(c=>new Map(faces(c).map((f,j)=>[ids.get(key(f)),j%2?-1n:1n]).filter(([i])=>i!==undefined)));}
const A=boundary(R,M),D=boundary(M,U);
for(const d of D){const s=new Map();for(const [j,z] of d)for(const [i,w] of A[j])s.set(i,(s.get(i)||0n)+z*w);assert([...s.values()].every(x=>x===0n));}
// Unimodular column elimination. Each pivot is a literal unit in the
// current residual; clearing its row preserves the integral image.
function unitRank(input){const c=input.map(x=>new Map(x));let rank=0;
  for(let k=0;k<c.length;k++){
    let j=k,p;for(;j<c.length;j++){p=[...c[j]].find(([,x])=>x===1n||x===-1n);if(p)break;}
    if(j===c.length){assert(c.slice(k).every(x=>x.size===0),'nonzero residual without unit');break;}
    [c[k],c[j]]=[c[j],c[k]];const [i,z]=p;
    for(let l=k+1;l<c.length;l++){const q=c[l].get(i);if(q===undefined)continue;for(const [h,w] of c[k]){const x=(c[l].get(h)||0n)-q*z*w;if(x===0n)c[l].delete(h);else c[l].set(h,x);}}
    rank++;
  }return rank;
}
const aRank=unitRank(A),dRank=unitRank(D);assert.equal(dRank,U.length);assert.equal(aRank+dRank,M.length);
const cand=new Map();for(const t of M)for(let v=0;v<V.length;v++)if(!t.includes(v)){const u=t.concat(v).sort((a,b)=>a-b);cand.set(key(u),u);}
let compatible=0;for(const u of cand.values()){
  const d=new Map(faces(u).map((f,j)=>[mi.get(key(f)),j%2?-1n:1n]).filter(([i])=>i!==undefined));const s=new Map();for(const [j,z] of d)for(const [i,w] of A[j])s.set(i,(s.get(i)||0n)+z*w);
  if([...s.values()].every(x=>x===0n)){compatible++;assert(ui.has(key(u)));}
}
assert.equal(compatible,U.length);
let minDegree=Infinity,minCycle=Infinity,maxCycle=0;
const histogram={};
for(const r of R){const inside=f=>r.every(v=>f.includes(v));const mids=M.filter(inside);const ups=U.filter(inside);const nodes=mids.map(f=>f.find(v=>!r.includes(v)));const adjacency=new Map(nodes.map(v=>[v,[]]));
  for(const u of ups){const [a,b]=u.filter(v=>!r.includes(v));adjacency.get(a).push(b);adjacency.get(b).push(a);}
  for(const nb of adjacency.values()){assert(nb.length>=2);minDegree=Math.min(minDegree,nb.length);}
  const seen=new Set();let components=0;for(const v of nodes){if(seen.has(v))continue;components++;const q=[v];seen.add(v);for(const a of q)for(const b of adjacency.get(a))if(!seen.has(b)){seen.add(b);q.push(b);}}
  const cycles=ups.length-nodes.length+components;assert(cycles>=1);minCycle=Math.min(minCycle,cycles);maxCycle=Math.max(maxCycle,cycles);histogram[cycles]=(histogram[cycles]||0)+1;
}
console.log(JSON.stringify({base:base.slice(0,3).map(f=>f.length),subdivision:sd.slice(0,3).map(f=>f.length),suspension:K.map(f=>f.length),rankA:aRank,rankD:dRank,ADZero:true,unitElimination:true,integralExact:true,injectiveD:true,nonzeroUpperCandidates:cand.size,compatibleNonzeroUppers:compatible,allExisting:true,lowerEdgesChecked:R.length,minLinkDegree:minDegree,minLinkCycleRank:minCycle,maxLinkCycleRank:maxCycle,linkCycleRankHistogram:histogram},null,2));
