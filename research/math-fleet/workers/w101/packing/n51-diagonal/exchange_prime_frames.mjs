import {gatherSmallRectangles} from "./guillotine_rectangle_subassemblies.mjs";

// Replace a rectangular patch of a checked prime frame with a checked rectangle
// from the guillotine closure. Distinct external labels and identical oriented
// dimensions give a valid new board. Skip unresolved source leaves.
export function exchangeInPrimeFrames(hosts,maximumLabel,span,nodes,construct,limit=40000) {
  const masks = Array.from({length:span+1},()=>new Set());
  const byDimensions=new Map(), drawn=new Map(), output=[];
  const key=(w,h)=>Math.min(w,h)*(span+1)+Math.max(w,h);
  for(let id=0;id<nodes.length;id++) {
    const a=nodes[id];masks[a.w].add(a.mask);
    const k=key(a.w,a.h);if(!byDimensions.has(k))byDimensions.set(k,[]);
    byDimensions.get(k).push(id);
  }
  let patches=0,matched=0,unknownGeometry=0;
  for(const a of hosts){
    if(a.height>span||a.width>span||BigInt("0x"+a.mask)>=1n<<BigInt(maximumLabel))continue;
    const board=Number.parseInt(a.mask,16), original=new Map(a.tiles.map(t=>[t[0],t]));
    const parts=gatherSmallRectangles(a.tiles,maximumLabel,span);
    for(const [k,x,y,w,h] of a.tiles)parts.push({w,h,T:[[k,0,0,w,h]]});
    for(const p of parts){
      if(p.T.length===a.tiles.length)continue;
      patches++;
      const insideLabels=new Set(p.T.map(t=>t[0]));
      const old=p.T.reduce((z,t)=>z+2**(t[0]-1),0);
      const rest=board-old,lo=rest>>>0,hi=Math.floor(rest/4294967296);
      const donorIds=byDimensions.get(key(p.w,p.h))??[];
      const [label,x0,y0]=p.T[0], origin=original.get(label);
      const x=origin[1]-x0, y=origin[2]-y0;
      for(const id of donorIds){
        const d=nodes[id];if((d.lo&lo)||(d.hi&hi))continue;
        const next=rest+d.mask;if(masks[a.width].has(next))continue;
        matched++;
        if(!drawn.has(id))drawn.set(id,construct(id));
        const tiles=drawn.get(id);
        if(!tiles){unknownGeometry++;continue;}
        const translated=d.w===p.w
          ? tiles.map(([k,u,v,w,h])=>[k,x+u,y+v,w,h])
          : tiles.map(([k,u,v,w,h])=>[k,x+v,y+u,h,w]);
        masks[a.width].add(next);
        output.push({width:a.width,height:a.height,mask:next.toString(16),
          tiles:a.tiles.filter(t=>!insideLabels.has(t[0])).concat(translated)});
        if(output.length>=limit)return {patches,matched,unknownGeometry,capped:true,rectangles:output};
      }
    }
  }
  return {patches,matched,unknownGeometry,capped:false,rectangles:output};
}
