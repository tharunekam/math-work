// Enumerate only rule-bearing bits in each intermediate square inventory.
// Parent pointers are retained so a found final partition can recover the
// signed coordinates and rectangle substitutions for every participating board.
export function prepareRestrictedClosure(rules) {
  const by=Array.from({length:321},()=>[]), indices=new Map;
  let ruleParents=0n;
  for(const [k,h] of rules){
    const bit=1n<<BigInt(k-1),child=BigInt("0x"+h);
    if(!child || child>=bit)throw Error("A substitution must strictly reduce its labels");
    by[k].push(child);indices.set(bit,k);ruleParents|=bit;
  }
  return (seeds,allowed,eligible,possible)=>{
    const viable=by.map(list=>list.filter(child=>!(child&~eligible)));
    const values=[],ancestry=[],seen=new Map,positive=[];
    function add(m,parent){if(seen.has(m)||(possible&&!possible(m)))return;seen.set(m,values.length);values.push(m);ancestry.push(parent);}
    for(const seed of seeds)add(seed,null);
    for(let i=0;i<values.length;i++) {
      const m=values[i];
      if(!(m&~allowed))positive.push(m);
      for(let active=m&ruleParents;active;){
        const bit=active&-active,k=indices.get(bit),other=m^bit;active^=bit;
        for(const child of viable[k])if(!(child&other))add(other|child,[i,k,child]);
      }
    }
    function recipe(m) {
      let i=seen.get(m);if(i===undefined||m&~allowed)throw Error("Not an admissible board");
      const steps=[];while(ancestry[i]){const [p,k,child]=ancestry[i];steps.push([k,child.toString(16)]);i=p;}
      return {mask:m.toString(16),root:values[i].toString(16),replacements:steps.reverse()};
    }
    return {positive,visited:values.length,recipe};
  };
}
