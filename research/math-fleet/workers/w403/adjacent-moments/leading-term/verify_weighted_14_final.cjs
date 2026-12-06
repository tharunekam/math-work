"use strict";

const assert=require("node:assert/strict");
const {neighborhoods}=require("./verify_weighted_21.cjs");
const {exactFactorialHeads}=require("./large_order_prefix.cjs");
const {replayWindowSegments}=require("./shared_prefix_windows.cjs");
const previous=require("./weighted-separation-14-layers.json");
const certificate=require("./weighted-separation-14-final.json");

function verify(){
  const grid=neighborhoods(14);
  const keys=rows=>rows.map(([c,n])=>c+"/"+n).sort();
  assert.deepEqual(keys(certificate.rows.map(row=>[row.ordinary,row.exceptional])),
    keys(previous.residual_cardinalities));
  for(const row of certificate.rows) {
    const p=row.ordinary,q=row.exceptional+2;
    const pair=grid.active.find(v=>v.p===Math.min(p,q)&&v.q===Math.max(p,q));
    assert(pair && pair.exponents.includes(14));
    const profiles=process.argv.includes("--second-precision")?[row.first,row.second]:[row.first];
    for(const profile of profiles){
      const segments=profile.map(stage=>{
        const {headBits,maxHeight,guardBits,extraBits,adaptive}=stage.options;
        const heads=exactFactorialHeads([p,q],headBits);
        const unit=1n<<BigInt(headBits-61);
        for(const [order,k] of [[pair.p,pair.kp],[pair.q,pair.kq]]){
          const [lo,hi]=heads[order].map(BigInt);
          assert(BigInt(k)*unit<=lo && hi<=(BigInt(k)+2n)*unit);
        }
        return {heads,maxHeight,guardBits,extraBits,adaptive};
      });
      const observed=replayWindowSegments(p,q,14,segments);
      assert.deepEqual(observed,profile.map(stage=>stage.result));
      assert.equal(observed.at(-1).remaining,0);
      assert.equal(observed.at(-1).stages.at(-1).last,row.last_occupied);
    }
  }
  console.log("Both remaining minimum-14 cardinality pairs have empty frontiers.");
}
if(require.main===module)verify();
