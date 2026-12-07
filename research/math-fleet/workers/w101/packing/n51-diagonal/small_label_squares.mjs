// Fast full-side join closure for the first 51 labels. Inventory integers are
// exactly representable; low/high 32-bit bitwise checks avoid BigInt in the
// innermost pair loop. A sparse low-seven-bit index removes conflicting pairs.
export function smallLabelSquares(n,span,donors,maxStates=1000000,maxPairs=1000000000, afterClosure=null) {
  if(!Number.isSafeInteger(n)||n<1||n>51) throw Error("requires 1..51 labels");
  const nodes=[],seen=Array.from({length:span+1},()=>new Set());
  const edges=Array.from({length:span+1},()=>new Map());
  let attempts=0,capped=false;
  function add(mask,w,h,first,second,common){
    if(w>h)[w,h]=[h,w];
    if(h>span||seen[w].has(mask))return;
    seen[w].add(mask);
    nodes.push({mask,lo:mask>>>0,hi:Math.floor(mask/4294967296),w,h,first,second,common});
    if(nodes.length>=maxStates)capped=true;
  }
  for(let k=1;k<=n;k++)add(2**(k-1),k,k+1,-1,-1,k);
  for(let d=0;d<donors.length;d++){
    const r=donors[d],m=Number.parseInt(r.mask,16);
    if(!Number.isSafeInteger(m)||m>=2**n||r.height>span)continue;
    add(m,r.width,r.height,-2,d,0);
  }
  const initial=nodes.length;
  function index(id,common,extension){
    const key=nodes[id].lo&127, m=edges[common];
    if(!m.has(key))m.set(key,[]);
    m.get(key).push(id,extension);
  }
  function join(id,common,extension){
    if(extension>=span)return;
    const a=nodes[id], free=127^(a.lo&127), m=edges[common];
    for(let sub=free;;sub=(sub-1)&free){
      const bucket=m.get(sub);
      if(bucket)for(let z=0;z<bucket.length;z+=2){
        const h=extension+bucket[z+1];if(h>span)continue;
        if(++attempts>maxPairs){capped=true;return;}
        const b=nodes[bucket[z]];
        if((a.lo&b.lo)||(a.hi&b.hi))continue;
        add(a.mask+b.mask,common,h,id,bucket[z],common);
        if(capped)return;
      }
      if(!sub)break;
    }
  }
  let processed=0;
  while(processed<nodes.length&&!capped){
    const id=processed++, a=nodes[id];
    join(id,a.w,a.h);if(capped)break;
    if(a.w!==a.h)join(id,a.h,a.w);if(capped)break;
    index(id,a.w,a.h);if(a.w!==a.h)index(id,a.h,a.w);
  }
  const transpose=tiles=>tiles.map(([k,x,y,w,h])=>[k,y,x,h,w]);
  function construct(id){
    const a=nodes[id];
    if(a.first===-1)return [[a.common,0,0,a.w,a.h]];
    if(a.first===-2)return donors[a.second].tiles??null;
    const first=construct(a.first),second=construct(a.second);
    if(!first||!second)return null;
    const l=nodes[a.first],r=nodes[a.second],c=a.common;
    const lower=l.w===c?first:transpose(first),upper=r.w===c?second:transpose(second);
    const dy=l.w===c?l.h:l.w;
    const joined=lower.concat(upper.map(([k,x,y,w,h])=>[k,x,y+dy,w,h]));
    return a.w===c?joined:transpose(joined);
  }
  function recipe(id){
    const a=nodes[id];
    if(a.first===-1)return {oblong:a.common};
    if(a.first===-2){
      const d=donors[a.second];
      return {donor:d.mask,width:d.width,height:d.height};
    }
    return {w:a.w,h:a.h,common:a.common,first:recipe(a.first),second:recipe(a.second)};
  }
  const squares=[];
  for(let i=0;i<nodes.length;i++){
    const a=nodes[i];if(a.w!==a.h)continue;
    const tiles=construct(i);
    squares.push({mask:a.mask.toString(16),side:a.w,...(tiles?{tiles}:{recipe:recipe(i)})});
  }
  const expansion=afterClosure ? afterClosure(nodes,construct,recipe) : undefined;
  return {expansion,status:capped?"partial":"exhausted",n,span,initial,states:nodes.length,processed,
    disjointLowSevenCandidates:attempts,squares};
}

export function expandRectangleRecipe(recipe, donors) {
  if (recipe.oblong) {
    const k=recipe.oblong;
    return {width:k,height:k+1,tiles:[[k,0,0,k,k+1]]};
  }
  if (recipe.donor) {
    const leaf=donors.get([recipe.width,recipe.height,recipe.donor].join("/"));
    if (!leaf) throw Error("Missing coordinate leaf " + recipe.donor);
    return leaf;
  }
  const a=expandRectangleRecipe(recipe.first,donors), b=expandRectangleRecipe(recipe.second,donors);
  const transpose=tiles=>tiles.map(([k,x,y,w,h])=>[k,y,x,h,w]);
  const orient=r=>r.width===recipe.common ? r.tiles : transpose(r.tiles);
  const dy=a.width===recipe.common ? a.height : a.width;
  const joined=orient(a).concat(orient(b).map(([k,x,y,w,h])=>[k,x,y+dy,w,h]));
  return {width:recipe.w,height:recipe.h,tiles:recipe.w===recipe.common ? joined : transpose(joined)};
}
