/** Complete all prefix and one-unknown-square continuations of one certified strip square. */
export function searchStripAnchor(anchor, index, rules, ready, descendants, prepare, covers, tails) {
  const first=BigInt("0x"+anchor.mask), allowed=((1n<<64n)-1n)^first;
  const candidates=index.filter(allowed);
  let family, guarded;
  if(candidates.survivors.length<150) {
    guarded=candidates.survivors.length;
    family=ready(candidates.survivors,allowed,candidates.eligible);
  } else {
    const bounds=descendants(rules,allowed);
    const roots=candidates.survivors.filter(bounds.possible);
    guarded=roots.length;
    family=prepare(bounds.retained)(roots,allowed,bounds.eligible,bounds.possible);
  }
  const complete=covers(family.positive,first,Math.max(53,first.toString(2).length),64,30000000);
  const sorted=family.positive.sort((a,b)=>a<b?-1:a>b?1:0), membership=new Set(sorted);
  const unfinished=tails({lookup:m=>membership.has(m)?true:undefined},
    {nrows:sorted.length,value:i=>sorted[i]},anchor.mask,64,64,1000000);
  const tailCandidates=unfinished.found.filter(v=>v.n>=53).map(c=>({
    ...c,otherRecipes:c.otherBoards.map(h=>family.recipe(BigInt("0x"+h))),anchorRecipe:anchor
  }));
  return {h:anchor.mask,raw:candidates.survivors.length,guarded,visited:family.visited,
    positive:sorted.length,complete,cliqueNodes:unfinished.nodes,cliqueLimited:unfinished.limited,tailCandidates,
    ...(complete.status==="witness"?{recipes:complete.chosen.map(h=>family.recipe(BigInt("0x"+h)))}:{})};
}
