import fs from "node:fs";
import {completeFrame} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/first44/perimeters/complete-frame.mjs";
import {forcedSpanChoices} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/first44/perimeters/free-span-support.mjs";
import {contactPattern,slotSystem,permuteSlots,boundedSlotLabels} from "./slot-contact-assignment.mjs";
import {candidateWindmills,ringOf,createSlabGate} from "./smallest-windmill.mjs";
function read(name){return JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));}
const data=read("case.json"), keys=data.residual, option=process.argv[2]??"order";
if(option==="order"){
  const saved=read("independent-order-assignments.json"),s=saved.sequencePair;
  const rows=slotSystem(s,134,contactPattern);
  if(rows.length!==saved.constraints)throw Error("constraint census differs");
  for(const record of saved.trials){
    const r=permuteSlots(keys,134,s,rows,record.orderLimit);
    if(JSON.stringify(record)!==JSON.stringify(r))throw Error("slot permutation discrepancy");
    console.log(JSON.stringify(r));
  }
  for(const r of saved.labelDifferenceTrials??[]){
    const fresh=boundedSlotLabels(keys,134,rows,keys,r.maxDiff,r.nodeLimit);
    if(JSON.stringify(r)!==JSON.stringify(fresh))throw Error("slot range discrepancy");
    console.log(JSON.stringify(fresh));
  }
}else if(option==="windmills"){
  const peer=read("near-134-packed.json"),guide=read("nearest-windmill-census.json");
  const donors=[read("independent-135x136.json").rows,peer.allTilesIn135.placed,peer.exact134.placed,data.hint134,...guide.supplemental135];
  const seen=new Set(), support=createSlabGate(forcedSpanChoices);
  let nodes=0,capped=0;
  for(const d of donors)for(const c of candidateWindmills(d,134,{perArm:14,keep:240})){
    const key=JSON.stringify(c.tiles);if(seen.has(key))continue;seen.add(key);
    const r=completeFrame(134,keys,c.tiles,10000,[],support.gate);
    nodes+=r.nodes;capped+=Number(r.cutoff);
    if(r.answer){console.log(JSON.stringify(r.answer));process.exit(0);}
  }
  if(seen.size!==guide.seen||nodes!==guide.nodes||capped!==guide.cutoff)throw Error("windmill census differs");
  console.log(JSON.stringify({placements:seen.size,nodes,capped,...support.stats()}));
}else if(option==="translations"){
  const bank=read("independent-windmill-boards.json").records, i=Number(process.argv[3]??0), budget=Number(process.argv[4]??1500), record=bank[i];
  const ring=ringOf(record.rows);
  if(JSON.stringify(ring.group)!==JSON.stringify(record.group))throw Error("windmill reconstruction differs");
  const {gate}=createSlabGate(forcedSpanChoices);let nodes=0,count=0;const unresolved=[];
  for(let x=0;x<=134-ring.width;x++)for(let y=0;y<=134-ring.height;y++){
    const poses=ring.group.map(([k,u,v,w,h])=>[k,x+u,y+v,w,h]);
    const r=completeFrame(134,keys,poses,budget,record.rows,gate);
    nodes+=r.nodes;count++;if(r.cutoff)unresolved.push([x,y]);
    if(r.answer){console.log(JSON.stringify(r.answer));process.exit(0);}
  }
  console.log(JSON.stringify({i,count,nodes,unresolved}));
}else throw Error("expected order, windmills or translations");
