// Every physical short height h names a checked h-by-2h oblong inventory.
// Replace the slots in a geometric similar-domino square independently,
// requiring all raw labels to be distinct across the entire square.
export function enumerateMacroFillings(frame,domains,visitLimit=250000,solutionLimit=10000) {
  const choices=frame.domains.map(h=>domains[h].map(hex=>({m:BigInt("0x"+hex),hex})));
  const assignments=Array(frame.domains.length).fill(null),found=new Map();
  let nodes=0,capped=false;
  function visit(slots,used) {
    if(++nodes>visitLimit){capped=true;return;}
    if(!slots.length){
      const hex=used.toString(16);
      if(!found.has(hex))found.set(hex,assignments.slice());
      if(found.size>=solutionLimit)capped=true;
      return;
    }
    let position=-1,best=null;
    for(let z=0;z<slots.length;z++){
      const id=slots[z],compatible=[];
      for(const d of choices[id]){
        if(d.m&used)continue;
        compatible.push(d);if(best&&compatible.length>=best.length)break;
      }
      if(!compatible.length)return;
      if(!best||compatible.length<best.length){best=compatible;position=z;}
    }
    const id=slots[position],rest=slots.filter(q=>q!==id);
    for(const d of best){
      assignments[id]=d.hex;visit(rest,used|d.m);assignments[id]=null;
      if(capped)return;
    }
  }
  visit(choices.map((_,j)=>j),0n);
  return {id:frame.id,scale:frame.g,side:frame.side,domains:frame.domains,nodes,
    status:capped?"PARTIAL":"EXHAUSTED",solutions:[...found]};
}
