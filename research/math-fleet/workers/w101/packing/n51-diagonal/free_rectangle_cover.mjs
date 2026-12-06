// Assemble a prescribed inventory from actual oblong rectangles by full-side joins.
// A recovered tree includes coordinates at every leaf; acceptance is independently
// validated cell by cell. A state exceeding either caller budget is reported partial.
export function coverRectangle(target, targetWidth, targetHeight, donors,
                               maxStates=200000, maxPairs=10000000, collectSquares=false, returnRecipes=false, tryPinwheel=false, visitRectangles=null) {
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
  let pinwheel = null;
  if (tryPinwheel && witness === null) {
    pinwheel = coverPinwheel(reduced,limit,wanted,nodes,maxPairs);
    if (pinwheel.capped) capped = true;
    if (pinwheel.parts) {
      witness = nodes.length;
      nodes.push({mask:wanted,w:reduced,h:limit,parts:pinwheel.parts});
    }
  }
  function recipe(id) {
    const a = nodes[id];
    if (a.parts) return {w:a.w,h:a.h,parts:a.parts.map(({id,...part})=>({...part,child:recipe(id)}))};
    if (a.archive) return {archive:a.archive,w:a.w,h:a.h};
    if (a.leaf) return {tiles:a.leaf,w:a.w,h:a.h};
    return {common:a.common,w:a.w,h:a.h,first:recipe(a.first),second:recipe(a.second)};
  }
  function reconstruct(id) {
    const a = nodes[id];
    if (a.parts) return a.parts.flatMap(p => reconstruct(p.id).map(([k,x,y,w,h]) =>
      nodes[p.id].w === p.w ? [k,x+p.x,y+p.y,w,h] : [k,y+p.x,x+p.y,h,w]));
    if (a.leaf) return a.leaf;
    if (a.archive) throw Error("An external square needs its archived coordinates; request a recipe");
    const transpose = tiles => tiles.map(([k,x,y,w,h]) => [k,y,x,h,w]);
    const align = j => nodes[j].w === a.common ? reconstruct(j) : transpose(reconstruct(j));
    const lower = align(a.first), upper = align(a.second);
    const dy = nodes[a.first].w === a.common ? nodes[a.first].h : nodes[a.first].w;
    const tiles = lower.concat(upper.map(([k,x,y,w,h]) => [k,x,y+dy,w,h]));
    return a.w === a.common ? tiles : transpose(tiles);
  }
  if(visitRectangles)visitRectangles(nodes,reconstruct);
  let tiles = witness === null || returnRecipes ? null : reconstruct(witness);
  const witnessRecipe = witness !== null && returnRecipes ? recipe(witness) : undefined;
  if (tiles && targetWidth > targetHeight) tiles = tiles.map(([k,x,y,w,h])=>[k,y,x,h,w]);
  const squares = collectSquares ? nodes.flatMap((node,id) => node.w === node.h ?
    [{side:node.w,mask:node.mask.toString(16),...(collectSquares === "inventory" ? {} : returnRecipes ? {recipe:recipe(id)} : {tiles:reconstruct(id)})}] : []) : undefined;
  return {squares,witnessRecipe, status:witness !== null ? "witness" : capped ? "partial" : "exhausted-family",
    states:nodes.length,processed,pairs,donorCount,tiles,...(pinwheel ? {pinwheelAttempts:pinwheel.attempts} : {})};
}

// The four outside rectangles turn around a central fifth rectangle. Coordinates
// are specified with the lower arm extending from the left wall and the right
// arm extending from the bottom wall. Reflection covers the other handedness.
export function coverPinwheel(width,height,target,nodes,limit=10000000) {
  const byWidth = Array.from({length:width+1}, () => []);
  const byHeight = Array.from({length:height+1}, () => []);
  const dimensions = new Map(), all = [];
  function add(id,w,h) {
    if (w>=width || h>=height) return;
    const rect={id,w,h,m:nodes[id].mask};
    const key=w*(height+1)+h;
    if(!dimensions.has(key)) dimensions.set(key,new Map());
    dimensions.get(key).set(rect.m,rect);
    byWidth[w].push(rect); byHeight[h].push(rect); all.push(rect);
  }
  for(let i=0;i<nodes.length;i++){
    const {w,h}=nodes[i];
    add(i,w,h); if(w!==h)add(i,h,w);
  }
  let attempts=0;
  for(const bottom of all){
    const x2=bottom.w,y1=bottom.h;
    for(const right of byWidth[width-x2]){
      const y2=right.h;
      if(y2<=y1 || (bottom.m&right.m))continue;
      const br=bottom.m|right.m;
      for(const left of byHeight[height-y1]){
        const x1=left.w;
        if(x1>=x2 || (br&left.m))continue;
        const upper=dimensions.get((width-x1)*(height+1)+height-y2);
        const central=dimensions.get((x2-x1)*(height+1)+y2-y1);
        if(!upper || !central)continue;
        const used=br|left.m;
        for(const [upperMask,top] of upper){
          if(++attempts>limit)return {attempts,capped:true,parts:null};
          if(used&upperMask)continue;
          const middle=central.get(target^(used|upperMask));
          if(!middle)continue;
          const parts=[[bottom,0,0],[right,x2,0],[top,x1,y2],[left,0,y1],[middle,x1,y1]]
            .map(([r,x,y])=>({id:r.id,x,y,w:r.w,h:r.h}));
          return {attempts,capped:false,parts};
        }
      }
    }
  }
  return {attempts,capped:false,parts:null};
}
