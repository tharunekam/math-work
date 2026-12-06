export function enumerateHighRectangleLifts(rows,start,stop,dimensionCap,labelCap,geometry,possible) {
  const found=new Map(),statistics=[];
  for(let i=start;i<stop;i++) {
    const source=geometry.decodeRectangle(rows[i]),scaled=source.tiles.map(([k,x,y])=>[k,x*source.h,y*source.w,k*source.h,k*source.w]);
    const corners=geometry.fourCorners(scaled),counts=[];
    for(let c=0;c<2**corners.length;c++){
      const model=geometry.model(source,c);
      counts.push(geometry.enumerateModel(model,dimensionCap,(r,gray,scale)=>{
        if(!(r.mask>>BigInt(labelCap))||!possible(r.mask))return;
        const mask=r.mask.toString(16),id=r.u+","+r.v+","+mask;
        if(!found.has(id))found.set(id,[r.u,r.v,mask,i,c,gray,scale]);
      }));
    }
    statistics.push({index:i,counts});
  }
  return {start,stop,dimensionCap,labelCap,statistics,rectangles:[...found.values()]};
}
