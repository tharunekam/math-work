/** Check all lower square continuations for one fixed group of upper squares.
 * The potential label union ignores collisions, so a missing label proves
 * an exclusion. Budget and raw-root cutoffs produce explicit unfinished rows.
 */
export function lowerCoverSolver(index,rules,descendants,prepare,cover) {
  const children=Array.from({length:321},()=>[]);
  for(const [parent,hex] of rules)children[parent].push(BigInt("0x"+hex));
  function support(seeds,eligible) {
    let labels=0n;
    for(const seed of seeds)labels|=seed;
    for(let k=320;k>0;k--)if(labels&1n<<BigInt(k-1)) {
      for(const child of children[k])if(!(child&~eligible))labels|=child;
    }
    return labels;
  }
  return (hex,rootLimit,coverBudget)=>{
    const target=BigInt("0x"+hex),q=index.filter(target),ans={h:hex,raw:q.survivors.length};
    let missing=target&~support(q.survivors,q.eligible);
    if(missing)return {...ans,status:"missing-potential",missing:missing.toString(16)};
    const bounds=descendants(rules,target),seeds=q.survivors.filter(bounds.possible);
    ans.guarded=seeds.length;missing=target&~support(seeds,bounds.eligible);
    if(missing)return {...ans,status:"missing-guarded",missing:missing.toString(16)};
    if(seeds.length>rootLimit)return {...ans,status:"deferred"};
    const family=prepare(bounds.retained)(seeds,target,bounds.eligible,bounds.possible);
    ans.visited=family.visited;ans.positive=family.positive.length;
    missing=target&~family.positive.reduce((s,v)=>s|v,0n);
    if(missing)return {...ans,status:"missing",missing:missing.toString(16)};
    const c=cover(family.positive,126)(target,126,coverBudget);
    return {...ans,status:c.status,cover:c,...(c.status==="witness"?{recipes:c.chosen.map(h=>family.recipe(BigInt("0x"+h)))}:{})};
  };
}
