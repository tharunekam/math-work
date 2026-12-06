/** Add nonslicing five-panel rectangles with either enclosing aspect ratio. */
function changedWindmills(rectangles,cap,firstChanged=0){
  const oriented=[],byHeight=new Map(),byWidth=new Map(),byShape=new Map();
  function append(map,key,row){if(!map.has(key))map.set(key,[]);map.get(key).push(row);}
  for(let id=0;id<rectangles.length;id++){
    const [u,v,h]=rectangles[id],m=BigInt('0x'+h);
    for(const [w,z]of u===v?[[u,v]]:[[u,v],[v,u]]){
      const p={w,h:z,m,id};oriented.push(p);
      append(byHeight,z,p);append(byWidth,w,p);append(byShape,w+'/'+z,p);
    }
  }
  const seeds=new Set(rectangles.map(r=>r.slice(0,3).join('/'))),found=new Map();
  const stats={centralLeft:0,bottom:0,right:0,complete:0};
  // Rotating a windmill preserves the resulting dimensions and inventory.
  // If an outside panel is new, rotate it into the left slot; if the
  // central panel is new, allow every left slot. Only output geometry
  // coordinates may change under this canonicalization.
  const fresh=oriented.filter(p=>p.id>=firstChanged);
  for(const mid of oriented)for(const left of mid.id>=firstChanged?oriented:fresh){
    const g=mid.w,q=mid.h,c=left.w,b=left.h-q;
    if(b<=0||(mid.m&left.m))continue;stats.centralLeft++;
    const first=mid.m|left.m;
    for(const bottom of byHeight.get(b)||[]){
      if(bottom.w<=g||(first&bottom.m))continue;
      const width=c+bottom.w;if(width>cap)continue;stats.bottom++;
      const second=first|bottom.m,r=bottom.w-g;
      for(const right of byWidth.get(r)||[]){
        if(right.h<=q||(second&right.m))continue;
        const height=b+right.h;if(height>cap)continue;stats.right++;
        const third=second|right.m,t=right.h-q;
        for(const top of byShape.get((c+g)+'/'+t)||[]){
          if(third&top.m)continue;
          stats.complete++;
          const hex=(third|top.m).toString(16),u=Math.min(width,height),v=Math.max(width,height);
          const key=[u,v,hex].join('/');if(seeds.has(key)||found.has(key))continue;
          found.set(key,[u,v,hex,{width,height,c,b,g,q,donors:[left.id,bottom.id,right.id,top.id,mid.id]}]);
        }
      }
    }
  }
  return {stats,rows:[...found.values()]};
}
export {changedWindmills};
