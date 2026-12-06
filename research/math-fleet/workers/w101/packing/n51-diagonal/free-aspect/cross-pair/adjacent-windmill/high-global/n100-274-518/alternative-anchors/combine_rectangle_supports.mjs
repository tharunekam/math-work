/** Replace each raw ancestor tile independently using its already-verified
 * list of possible leaf masks. The final leaf sets must be disjoint. The
 * callback receives the exact representatives used by the construction. */
export function combineRectangleSupports(word, options, accept) {
 const original=BigInt('0x'+word),items=[];
 for(let m=original;m;m&=m-1n){
  const bit=m&-m,k=bit.toString(2).length,choices=options.get(k);
  if(!choices?.length)return {nodes:0,completions:0};
  items.push({k,bit,choices});
 }
 items.sort((a,b)=>a.choices.length-b.choices.length||a.k-b.k);
 const changes=[];let nodes=0,completions=0;
 function join(i,used){
  nodes++;
  if(i===items.length){completions++;if(used!==original)accept(used,changes.slice());return;}
  const {k,bit,choices}=items[i];
  for(const leaves of choices)if(!(used&leaves)){
   if(leaves!==bit)changes.push([k,leaves.toString(16)]);
   join(i+1,used|leaves);
   if(leaves!==bit)changes.pop();
  }
 }
 join(0,0n);
 return {nodes,completions};
}
