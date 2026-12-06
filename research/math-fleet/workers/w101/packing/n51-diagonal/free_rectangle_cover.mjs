// Assemble a prescribed inventory from actual oblong rectangles by full-side joins.
// A recovered tree includes coordinates at every leaf; acceptance is independently
// validated cell by cell. A state exceeding either caller budget is reported partial.
export function coverRectangle(target, targetWidth, targetHeight, donors,
                               maxStates=200000, maxPairs=10000000, collectSquares=false, returnRecipes=false) {
  const wanted = typeof target === "bigint" ? target : BigInt("0x" + target);
  const limit = Math.max(targetWidth, targetHeight), reduced = Math.min(targetWidth, targetHeight);
  const nodes = [], seen = Array.from({length:limit+1}, () => new Map());
  const edges = Array.from({length:limit+1}, () => []);
  let pairs = 0, witness = null, capped = false;
  function add(mask, w, h, data) {
    if (w > h) [w,h] = [h,w];
    if (w > reduced || h > limit || seen[w].has(mask)) return;
    const id = nodes.length;
    nodes.push({mask,w,h,...data});
    seen[w].set(mask, id);
    if (mask === wanted && w === reduced && h === limit) witness = id;
    else if (nodes.length >= maxStates) capped = true;
  }
  for (let bits=wanted,k=1; bits; k++,bits>>=1n)
    if (bits & 1n) add(1n << BigInt(k-1), k,k+1, {leaf:[[k,0,0,k,k+1]]});
  let donorCount = 0;
  for (const donor of donors) {
    const m = donor.bits;
    if ((m & wanted) !== m || donor.width > reduced || donor.height > limit) continue;
    donorCount++;
    add(m,donor.width,donor.height,donor.tiles ? {leaf:donor.tiles} : {archive:donor.mask});
  }
  function attach(id, common, extension) {
    if (extension >= limit) return;
    for (const [otherId, otherExtension] of edges[common]) {
      const combined = extension + otherExtension;
      if (combined > limit || (common > reduced && combined > reduced)) continue;
      if (++pairs > maxPairs) { capped = true; return; }
      const a = nodes[id], b = nodes[otherId];
      if ((a.mask & b.mask) !== 0n) continue;
      add(a.mask | b.mask, common,combined, {first:id,second:otherId,common});
      if (capped || witness !== null) return;
    }
  }
  let processed = 0;
  while (processed < nodes.length && !capped && witness === null) {
    const id = processed++, {w,h} = nodes[id];
    attach(id,w,h);
    if (!capped && witness === null && w !== h) attach(id,h,w);
    edges[w].push([id,h]);
    if (w !== h) edges[h].push([id,w]);
  }
  function recipe(id) {
    const a = nodes[id];
    if (a.archive) return {archive:a.archive,w:a.w,h:a.h};
    if (a.leaf) return {tiles:a.leaf,w:a.w,h:a.h};
    return {common:a.common,w:a.w,h:a.h,first:recipe(a.first),second:recipe(a.second)};
  }
  function reconstruct(id) {
    const a = nodes[id];
    if (a.leaf) return a.leaf;
    if (a.archive) throw Error("An external square needs its archived coordinates; request a recipe");
    const transpose = tiles => tiles.map(([k,x,y,w,h]) => [k,y,x,h,w]);
    const align = j => nodes[j].w === a.common ? reconstruct(j) : transpose(reconstruct(j));
    const lower = align(a.first), upper = align(a.second);
    const dy = nodes[a.first].w === a.common ? nodes[a.first].h : nodes[a.first].w;
    const tiles = lower.concat(upper.map(([k,x,y,w,h]) => [k,x,y+dy,w,h]));
    return a.w === a.common ? tiles : transpose(tiles);
  }
  let tiles = witness === null || returnRecipes ? null : reconstruct(witness);
  const witnessRecipe = witness !== null && returnRecipes ? recipe(witness) : undefined;
  if (tiles && targetWidth > targetHeight) tiles = tiles.map(([k,x,y,w,h])=>[k,y,x,h,w]);
  const squares = collectSquares ? nodes.flatMap((node,id) => node.w === node.h ?
    [{side:node.w,mask:node.mask.toString(16),...(returnRecipes ? {recipe:recipe(id)} : {tiles:reconstruct(id)})}] : []) : undefined;
  return {squares,witnessRecipe, status:witness !== null ? "witness" : capped ? "partial" : "exhausted-family",
    states:nodes.length,processed,pairs,donorCount,tiles};
}
