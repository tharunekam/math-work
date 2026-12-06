"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {neighborhoods}=require("./verify_weighted_21.cjs");
const {exactFactorialHeads}=require("./large_order_prefix.cjs");
const {replayLinearWindows}=require("./shared_prefix_windows.cjs");
const record=require("./weighted-separation-14-layers.json");

function verify(){
  const text=fs.readFileSync(path.join(__dirname,"weighted-separation-14-shallow.tsv"),"utf8").trimEnd();
  const before=text.split("\n").slice(1).map(line=>line.split("\t").map(Number)).filter(r=>r[5]>0);
  const key=(c,n)=>c+"/"+n;
  const unresolved=new Set(before.map(r=>key(r[0],r[1])));
  assert.equal(unresolved.size,101);
  const g=neighborhoods(14);
  const pairs=new Map(g.active.map(r=>[key(r.p,r.q),r]));
  function replay(groups){
    const closed=new Set();
    for(const group of groups){
      const {headBits,maxHeight,guardBits,extraBits}=group.options;
      const heads=exactFactorialHeads(group.head_orders.flatMap(([c,n])=>[c,n+2]),headBits);
      const unit=1n<<BigInt(headBits-61);
      for(const [c,n] of group.head_orders){
        assert(unresolved.has(key(c,n)));
        const p=c,q=n+2,pair=pairs.get(key(Math.min(p,q),Math.max(p,q)));
        assert(pair && pair.exponents.includes(14));
        for(const [order,k] of [[pair.p,pair.kp],[pair.q,pair.kq]]){
          const [lo,hi]=heads[order].map(BigInt);
          assert(BigInt(k)*unit<=lo && hi<=(BigInt(k)+2n)*unit);
        }
      }
      for(const row of group.rows){
        const [c,n]=row, id=key(c,n);
        assert(unresolved.has(id)&&!closed.has(id));
        assert(group.head_orders.some(([p,q])=>p===c&&q===n));
        const r=replayLinearWindows(c,n+2,14,heads,maxHeight,guardBits,extraBits);
        assert.deepEqual([r.nodes,r.peak,r.stages.at(-1).last,r.remaining],row.slice(2));
        if(!r.remaining)closed.add(id);
      }
    }
    assert.equal(closed.size,record.newly_closed);
    const rest=[...unresolved].filter(id=>!closed.has(id)).sort();
    assert.deepEqual(rest,record.residual_cardinalities.map(([c,n])=>key(c,n)).sort());
  }
  replay(record.first);
  if(process.argv.includes("--second-precision"))replay(record.second);
  console.log(record.newly_closed+" of the 101 minimum-14 residual cardinality pairs have empty frontiers.");
}
if(require.main===module)verify();
