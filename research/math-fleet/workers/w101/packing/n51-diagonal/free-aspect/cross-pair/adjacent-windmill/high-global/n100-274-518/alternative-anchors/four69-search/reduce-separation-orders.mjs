export function reduceSeparationOrders(count, edges) {
  const bits=Array.from({length:count},(_,i)=>1n<<BigInt(i));
  const reach=[0,1].map(()=>bits.slice());
  for(const e of edges)reach[e.axis][e.before]|=bits[e.after];
  for(let axis=0;axis<2;axis++)for(let via=0;via<count;via++)for(let from=0;from<count;from++){
    if(reach[axis][from]&bits[via])reach[axis][from]|=reach[axis][via];
  }
  const reduced=edges.filter(e=>{
    for(let middle=0;middle<count;middle++){
      if(middle!==e.before&&middle!==e.after&&(reach[e.axis][e.before]&bits[middle])&&
        (reach[e.axis][middle]&bits[e.after]))return false;
    }
    return true;
  });
  const after=[0,1].map(()=>bits.slice());
  for(const e of reduced)after[e.axis][e.before]|=bits[e.after];
  for(let axis=0;axis<2;axis++)for(let via=0;via<count;via++)for(let from=0;from<count;from++){
    if(after[axis][from]&bits[via])after[axis][from]|=after[axis][via];
  }
  if(reach.some((row,axis)=>row.some((value,i)=>value!==after[axis][i])))throw new Error("lost order");
  return reduced;
}
