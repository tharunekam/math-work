import {closeInventoryMasks} from "./close_raw_rectangle_rules.mjs";

// Every replacement of a k by (k+1) oblong preserves its area, and all child
// labels are strictly smaller. A parent with no derivation terminating below
// maxLabel can be removed before closure. Conflicts may reject additional
// roots later; the calculation here is only a necessary condition.
export function prefixBoundedClosure(seeds, rules, maxLabel) {
  const prefix=(1n<<BigInt(maxLabel))-1n;
  let reducible=prefix;
  for(const [k,h] of [...rules].sort((a,b)=>a[0]-b[0])){
    const children=BigInt("0x"+h), parent=1n<<BigInt(k-1);
    if(children>=parent)throw Error("nondecreasing rectangle rule");
    if(!(children&~reducible))reducible|=parent;
  }
  const areaBound=maxLabel*(maxLabel+1)*(maxLabel+2)/3;
  function area(mask){
    let total=0;
    for(let bits=mask,k=1;bits;bits>>=1n,k++)if(bits&1n)total+=k*(k+1);
    return total;
  }
  const validSeeds=[...new Set(seeds)].filter(m=>!(m&~reducible)&&area(m)<=areaBound);
  const eligibleRules=rules.filter(([k,h])=>(reducible&(1n<<BigInt(k-1)))&&!(BigInt("0x"+h)&~reducible));
  const closure=closeInventoryMasks(validSeeds,eligibleRules);
  const masks=[...closure.known].filter(m=>!(m&~prefix));
  return {seedCount:validSeeds.length,intermediate:closure.known.size,masks};
}
