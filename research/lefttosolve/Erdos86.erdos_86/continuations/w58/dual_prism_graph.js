// node dual_prism_graph_replay.js
"use strict";
const range = n => Array.from({length:n}, (_, i) => i);
const assert = (p, why) => { if (!p) throw new Error(why); };
const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const fixed = (x,s) => ((x >> (s>>1)) & 1) === (s&1);
const on = (q,u) => q[0] !== (u>>1) && q[1] !== (u>>1) && fixed(q[2],u);
const dual = range(8).flatMap(u => range(8).filter(v => u<v && (u>>1)!==(v>>1)).map(v=>[u,v]));
const edges = range(16).flatMap(x => range(4).filter(i=>!(x & (1<<i))).map(i=>[x,i]));
const squares = [];
for (let i=0;i<5;++i) for (let j=i+1;j<5;++j)
  for (let x=0;x<32;++x) if (!(x & ((1<<i)|(1<<j)))) squares.push([i,j,x]);
const coords = ([i,j,x]) => [x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)];
const pairs = q => {const [x,y,z,w]=coords(q);return [[x,y],[x,z],[y,w],[z,w]];};
const slots = [[0,1,2,3],[4,5,6,7],[0,8,9,4],[1,8,10,5],[2,9,11,6],[3,10,11,7]];
let chartFaces=0, walls=0, corners=0, sideChecks=0, allowedMasks=0, unequalMasks=0, mixedWitnesses=0;
const numbered=new Set(), horizontal=new Set();
for (const t of dual) {
  const moving=range(4).filter(i=>!t.some(u=>(u>>1)===i));
  const p=t.reduce((x,u)=>x | ((u&1)<<(u>>1)),0);
  const lo=[...moving,p], hi=[...moving,p+16];
  const outline=pairs(lo).map(([x,y])=>[x, Math.log2(x^y)]);
  const vertical=outline.map(([x,i])=>[i,4,x]);
  const chart=[...pairs(lo),...pairs(hi),...coords(lo).map(x=>[x,x+16])];
  for (const [j,q] of [lo,hi,...vertical].entries()) {
    const f=squares.findIndex(z=>equal(z,q));
    assert(f>=0 && equal(slots[j].map(s=>chart[s]),pairs(q)),"Q5 face endpoint mismatch");
    ++chartFaces; numbered.add(f);
    if (j<2) horizontal.add(f);
  }
  for (const q of [lo,hi]) for(const u of range(8)) {
    assert(!t.includes(u)||on(q,u),"horizontal side");
    for(const i of q.slice(0,2)) assert(i<4 && !t.some(v=>(v>>1)===i),"horizontal moving axis");
    ++sideChecks;
  }
  for (const [j,[x,i]] of outline.entries()) {
    assert(edges.some(e=>equal(e,[x,i])) && t.every(u=>fixed(x,u)) && !t.some(u=>(u>>1)===i),"boundary edge");
    const q=vertical[j]; ++walls;
    for(const upper of [0,16]) for(const far of [0,1<<i]){
      const v=x+upper+far;assert(v<32&&coords(q).includes(v),"mixed corner");++corners;
    }
    for(const u of range(8)) {
      assert((u>>1)===i||!fixed(x,u)||on(q,u),"mixed side");++sideChecks;
    }
  }
}
for(let m=0;m<4096;++m){
  const count=slots.map(row=>row.reduce((s,i)=>s+((m>>i)&1),0));
  assert(count.reduce((a,b)=>a+b,0)===2*range(12).reduce((s,i)=>s+((m>>i)&1),0),"double incidence");
  if(count.some(v=>v===2||v===4))continue;
  ++allowedMasks;
  if((count[0]===0)!==(count[1]===0)){
    ++unequalMasks;
    const witnesses=count.slice(2).filter(v=>v===0).length;
    assert(witnesses>0,"horizontal disagreement with no empty wall");
    mixedWitnesses+=witnesses;
  }
}
assert(dual.length===24&&edges.length===32&&numbered.size===80&&horizontal.size===48,"Q5 chart coverage");
console.log(JSON.stringify({chartFaces,distinctQ5Faces:numbered.size,distinctHorizontal:horizontal.size,walls,corners,sideChecks,prismAssignments:4096,allowedMasks,unequalMasks,mixedWitnesses},null,2));
