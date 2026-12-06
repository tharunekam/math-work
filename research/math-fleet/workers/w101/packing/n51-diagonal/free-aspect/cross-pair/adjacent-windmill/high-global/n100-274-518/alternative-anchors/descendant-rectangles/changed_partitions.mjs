export function changedPartitions(anchors, rows, delta, first, last, cover, force, minimum, strips,
  {baselineBudget=160,patchBudget=350,maxDamaged=7,maxOrder=24}={}) {
  const old=rows.map(r=>[BigInt('0x'+r[2]),r]),add=delta.map(r=>[BigInt('0x'+r[2]),r]);
  const output=[],details=[];
  for(const [owner,,word] of anchors)if(first<=owner&&owner<last){
    const raw=BigInt('0x'+word),added=add.filter(([m])=>!(m&~raw)).map(r=>r[1]);
    if(!added.length)continue;
    const base=old.filter(([m])=>!(m&~raw)).map(r=>r[1]);
    const seed=cover(base,word,baselineBudget);
    const altered=force(word,seed.ids.map(i=>base[i]),base,added,minimum,strips,
        {maxDamaged,maxOrder,budget:patchBudget});
    const combined=base.concat(added),augmented=cover(combined,word,baselineBudget);
    const parts=altered.partitions;
    if(augmented.ids.some(i=>i>=base.length)&&augmented.count<=maxOrder){
       const selected=augmented.ids.map(i=>combined[i]);
       if(strips(518,selected.map(r=>r.slice(0,2))).possible)parts.push(selected);
    }
    const keys=new Set;
    for(const ps of parts){
       const ids=ps.map(r=>r.slice(0,3)),key=ids.map(r=>r.join('/')).sort().join(',');
       if(!keys.has(key)){keys.add(key);output.push([owner,ids]);}
    }
    details.push({owner,raw:word,original:base.length,added:added.length,seedSize:seed.count,
      seedComplete:seed.complete,augmentedSize:augmented.count,augmentedComplete:augmented.complete,
      patch:altered.stats,retained:keys.size});
  }
  return {first,last,details,output};
}