// Every square tiling of a prefix contains each requested high label. This
// search retains every choice for one rare label that can be extended to
// cover all remaining high labels by pairwise disjoint square inventories.
export function compatibleRareAnchors(squareMasks, labels, prefix, budget=100000000) {
  const prefixMask=(1n<<BigInt(prefix))-1n;
  const bits=labels.map(k=>1n<<BigInt(k-1));
  const masks=squareMasks.filter(m=>!(m&~prefixMask));
  const index=bits.map(b=>masks.filter(m=>m&b));
  const order=labels.map((_,i)=>i).sort((a,b)=>index[a].length-index[b].length);
  const first=order[0], allowed=[], partial=[];
  let checks=0, nodes=0;
  const dead=new Set;
  function feasible(used, ceiling) {
    nodes++;
    if(checks>=ceiling)return null;
    if(dead.has(used))return false;
    let choice=null;
    for(const i of order) {
      if(used&bits[i])continue;
      const options=[];
      for(const m of index[i]) {
        checks++;
        if(!(m&used)){options.push(m);if(choice&&options.length>=choice.length)break;}
      }
      if(!options.length){dead.add(used);return false;}
      if(!choice||options.length<choice.length)choice=options;
      if(choice.length===1)break;
    }
    if(choice===null)return true;
    for(const m of choice){const ans=feasible(used|m,ceiling);if(ans!==false)return ans;}
    dead.add(used);return false;
  }
  for(const m of index[first]){
    const outcome=feasible(m,checks+budget);
    if(outcome===true)allowed.push(m.toString(16));
    if(outcome===null)partial.push(m.toString(16));
  }
  return {prefix, mandatory:labels, pivot:labels[first], candidates:index[first].length,
    compatible:allowed,partial,nodes,checks};
}
