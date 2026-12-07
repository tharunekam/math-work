import {indexSeedClosure} from "./index_high_prefix_seeds.mjs";
import {prepareRestrictedClosure} from "./prepared_geometric_rules.mjs";
import {prepareHighCovers} from "./prepared_126_cover.mjs";

// A high-board family covers all labels above 126. Adding a low square to a
// previously exhausted cover can help only when its inventory is disjoint
// from every board in that chosen high part. Equal remainders share a search.
export function addedHighRemainders(highRows, lowBoards) {
  const byLow=Array.from({length:65536},()=>[]);
  for(const mask of lowBoards)byLow[Number(mask&65535n)].push(mask);
  const remainders=new Map;
  for(const [id,n,high,hex] of highRows) {
    const low=BigInt("0x"+hex),bits=Number(low&65535n);
    for(let s=bits;;s=(s-1)&bits){
      for(const mask of byLow[s]){
        if(mask&~low)continue;
        const target=low^mask;
        if(!remainders.has(target))remainders.set(target,{id,n,high,lowAnchor:mask.toString(16)});
      }
      if(!s)break;
    }
  }
  return remainders;
}

export function solveAddedHighRemainders(history,extras,rules) {
  const index=indexSeedClosure(history,extras,rules),closure=prepareRestrictedClosure(rules);
  return (target,budget=40000000)=>{
    const candidates=index.filter(target);
    const family=closure(candidates.survivors,target,candidates.eligible);
    let missing=target;
    for(const m of family.positive)missing&=~m;
    if(missing)return {seeds:candidates.survivors.length,visited:family.visited,boards:family.positive.length,
      status:"missing",missing:missing.toString(16)};
    const cover=prepareHighCovers(family.positive,126)(target,126,budget);
    return {seeds:candidates.survivors.length,visited:family.visited,boards:family.positive.length,
      ...cover,...(cover.status==="witness"?{derivations:cover.chosen.map(h=>family.recipe(BigInt("0x"+h)))}:{})};
  };
}
