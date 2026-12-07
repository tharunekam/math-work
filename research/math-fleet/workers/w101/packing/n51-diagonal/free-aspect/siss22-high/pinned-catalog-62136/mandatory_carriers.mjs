/** Every completing cover uses one board carrying each requested label.
 * For each candidate label build an optimistic mask of all its possible
 * ancestor labels under already guarded strictly decreasing substitutions.
 * Then materialize the complete carrier family of the rarest chosen label. */
export function mandatoryCarriers(index,rules,target,bounds,prepare) {
 const bd=bounds(rules,target),seeds=index.filter(target).survivors.filter(bd.possible);
 const by=Array.from({length:321},()=>[]);
 for(const [k,h] of bd.retained)by[k].push(BigInt("0x"+h));
 const counts=[];
 for(let k=Math.max(1,target.toString(2).length-20);k<=target.toString(2).length;k++){
   const bit=1n<<BigInt(k-1);if(!(target&bit))continue;let capable=bit;
   for(let j=k+1;j<by.length;j++)if(by[j].some(m=>!!(m&capable)))capable|=1n<<BigInt(j-1);
   const raw=seeds.reduce((n,m)=>n+Number(!!(m&capable)),0);
   counts.push({k,bit,capable,raw});
 }
 counts.sort((a,b)=>a.raw-b.raw||b.k-a.k);
 const {k,bit,capable,raw}=counts[0],family=prepare(bd.retained)(seeds.filter(m=>!!(m&capable)),target,bd.eligible,bd.possible);
 const carriers=family.positive.filter(m=>!!(m&bit));
 return {label:k,capable:capable.toString(16),raw,guardedAll:seeds.length,visited:family.visited,
   carrierCount:carriers.length,sourceCounts:counts.map(r=>[r.k,r.raw]),carriers:carriers.map(m=>family.recipe(m))};
}
