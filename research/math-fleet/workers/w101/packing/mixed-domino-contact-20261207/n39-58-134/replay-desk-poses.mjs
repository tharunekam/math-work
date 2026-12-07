import assert from "node:assert/strict";
import fs from "node:fs";
import {completeFrame} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/first44/perimeters/complete-frame.mjs";
import {forcedSpanChoices} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/first44/perimeters/free-span-support.mjs";

const read=f=>JSON.parse(fs.readFileSync(new URL(f,import.meta.url),"utf8"));
const data=read("case.json"),receipt=read("desk-pose-bounds.json");
const prior=read("../../n51-diagonal/N39-134-complete-contact-collapse.json").reference.B;
const common=prior.filter(p=>data.residual.includes(p[0]));
assert.equal(common.length,18);
for(const [d,expected] of receipt.byRelease.entries()){
  let count=0,nodes=0,capped=0;
  const selected=[];
  function search(start,left){
    if(left){
      for(let i=start;i<=common.length-left;i++){
        selected.push(i);search(i+1,left-1);selected.pop();
      }
      return;
    }
    const pinned=common.filter((_,i)=>!selected.includes(i));
    const run=limit=>completeFrame(134,data.residual,pinned,limit,data.hint134,forcedSpanChoices);
    let result=run(receipt.limit);count++;nodes+=result.nodes;
    if(result.cutoff){
      capped++;
      const labels=selected.map(j=>common[j][0]);
      result=run(75000);
      assert(receipt.resumed.some(r=>JSON.stringify(r[0])===JSON.stringify(labels)&&r[1]===result.nodes));
      assert(!result.cutoff);
    }
    assert.equal(result.answer,null);
  }
  search(0,d);
  assert.deepEqual([d,count,nodes,capped],expected);
}
console.log(JSON.stringify({cases:receipt.caseCount,lowerBound:7}));
