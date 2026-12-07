/** Construct complete disjoint boundary chains around a seed, requiring
 * that individual edges extend into the square and that the full boundary
 * leaves support for its gaps. Exact recovery decides the surviving frames.
 * Bounds on edge checks and tuple generation affect discovery only. */
function recoverFrontiers(side,seed,settings,ops) {
  const labels=seed.map(p=>p[0]).sort((a,b)=>a-b),boxes=labels.map(k=>({id:k,w:k,h:k+1})),
    all=(1n<<BigInt(labels.length))-1n,id=new Map(labels.map((k,i)=>[k,1n<<BigInt(i)]));
  const gap=ops.spatialGapGate(side,boxes),component=ops.freeComponentGate(side,boxes);
  const canonical=(edge,ps)=>ps.map(([k,x,y,w,h])=>edge===0?[k,x,y,w,h]:edge===1?[k,x,side-y-h,w,h]:
                                              edge===2?[k,y,x,h,w]:[k,y,side-x-w,h,w]);
  const cache=new Map(),stats={edgeProofs:0,edgesOpen:0,edgesExtended:0,postponed:0,gapRejections:0,componentRejections:0};
  const frameHashes=new Set(),examined=[];
  const result=ops.outerPerimeters(seed,side,settings.near,settings.cornerChoices,
      settings.chainCap,settings.keep,settings.minimumCornerLabel,settings.maxValid,{
    maxCombined:settings.maxCombined,
    edgeFilter:(edge,ps)=>{
      const row=canonical(edge,ps).sort((a,b)=>a[1]-b[1]),key=row.map(p=>p[0]+'x'+p[3]).join('/');
      if(cache.has(key))return cache.get(key);
      if(cache.size>=settings.maxEdgeChecks){stats.postponed++;return !settings.requireExtension;}
      const r=ops.edgeExtension(side,row,labels,settings.depth,{limit:settings.edgeBudget,hints:canonical(edge,seed)});
      if(r.status==='excluded')stats.edgeProofs++;else if(r.status==='partial')stats.edgesOpen++;else stats.edgesExtended++;
      const accept=settings.requireExtension?r.status==='extension':r.status!=='excluded';
      cache.set(key,accept);return accept;
    },
    frameFilter:(ps)=>{
      const k=JSON.stringify(ps.slice().sort((a,b)=>a[0]-b[0]));if(frameHashes.has(k))return false;frameHashes.add(k);
      const rem=ps.reduce((m,p)=>m^id.get(p[0]),all);
      if(!gap(rem,ps)){stats.gapRejections++;return false;}if(!component(rem,ps)){stats.componentRejections++;return false;}
      return true;
    }
  });
  for(const item of result.kept){
    const ids=new Set(item.frame.map(v=>v[0])),rest=labels.filter(k=>!ids.has(k)).map(k=>[k,k,k+1]);
    if(rest.length>38)continue;
    const projection=ops.fixedFrameEvents(side,item.frame,rest,{eventLimit:settings.frameBudget});
    examined.push({frame:item.frame,projection});
    if(projection.solution)break;
  }
  return {settings,stats:result.stats,filters:stats,examined};
}
export {recoverFrontiers};