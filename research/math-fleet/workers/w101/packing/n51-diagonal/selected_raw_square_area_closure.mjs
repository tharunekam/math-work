import {closeInventoryMasks} from "./close_raw_rectangle_rules.mjs";
// Rectangle refinements preserve the area of a square. Restricting the seed
// archive by positive first-square area is therefore exact for that subproblem,
// including ancestors with labels larger than the requested full prefix.
export function selectedSeedClosure(seedMasks, rules, areas) {
  const high=280, table=Array.from({length:Math.ceil(high/16)},()=>new Uint32Array(65536));
  for(let word=1;word<65536;word++){
    const b=word&-word, j=31-Math.clz32(b);
    for(let offset=0;offset<table.length;offset++){
      const k=1+16*offset+j;
      table[offset][word]=table[offset][word^b]+k*(k+1);
    }
  }
  const seedByArea=new Map([...areas].map(a=>[a,[]]));
  for(const mask of seedMasks){
    let area=0,chunk=mask,i=0;
    while(chunk){area+=table[i++][Number(chunk&65535n)];chunk>>=16n;}
    if(seedByArea.has(area))seedByArea.get(area).push(mask);
  }
  const cumulative=[];
  for(const [area,seeds] of seedByArea){
    const closure=closeInventoryMasks(seeds,rules);
    cumulative.push([area,[...closure.known]]);
  }
  return cumulative;
}