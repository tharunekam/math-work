/** Enumerate cyclic joins of five rectangular panels around one center.
 * Reflection gives the opposite winding, so only one orientation is needed.
 * Every child may be independently transposed.
 */
export function windmills(pool, cap, limit=50000000) {
  const byWidth=new Map(), byHeight=new Map(), exact=new Map(), seen=new Set();
  function add(table,key,item){if(!table.has(key))table.set(key,[]);table.get(key).push(item);}
  for(let i=0;i<pool.length;i++){
    const [u,v,hex]=pool[i], mask=BigInt("0x"+hex);
    seen.add(u+"/"+v+"/"+hex);
    for(const [w,h] of u===v?[[u,v]]:[[u,v],[v,u]]){
      const item={i,w,h,mask};add(byWidth,w,item);add(byHeight,h,item);add(exact,w+"/"+h,item);
    }
  }
  const widths=[...byWidth.keys()].sort((a,b)=>a-b),out=[];
  let shapeTests=0, joins=0;
  for(const cells of exact.values())for(const center of cells){
    const g=center.w,q=center.h;
    for(const c of widths){
      if(c+g>=cap)break;
      const tops=byWidth.get(c+g);if(!tops)continue;
      for(const left of byWidth.get(c)){
        const b=left.h-q;
        if(b<=0||(center.mask&left.mask))continue;
        const lm=center.mask|left.mask;
        for(const top of tops){
          const t=top.h,h=left.h+t;
          if(h>cap||(lm&top.mask))continue;
          const tm=lm|top.mask;
          for(const right of byHeight.get(t+q)||[]){
            const w=c+g+right.w;
            if(w>cap||(tm&right.mask))continue;
            const bottoms=exact.get((g+right.w)+"/"+b);if(!bottoms)continue;
            const rm=tm|right.mask;
            for(const bottom of bottoms){
              if(++shapeTests>limit)return {out,shapeTests,joins,limited:true};
              if(rm&bottom.mask)continue;
              joins++;
              const mask=(rm|bottom.mask).toString(16),u=Math.min(w,h),v=Math.max(w,h),key=u+"/"+v+"/"+mask;
              if(seen.has(key))continue;seen.add(key);
              const pieces=[[left,0,0],[bottom,c,0],[right,c+g,b],[top,0,b+q],[center,c,b]];
              out.push([u,v,mask,{windmill:[w,h],parts:pieces.map(([r,x,y])=>({
                x,y,width:r.w,height:r.h,source:pool[r.i]
              }))}]);
            }
          }
        }
      }
    }
  }
  return {out,shapeTests,joins,limited:false};
}
