/** Squares of exactly three already physical rectangles joined by full-edge cuts.
 * Each coordinate triple is a complete placement [panel-id,x,y,width,height].
 * The input prefix at firstNew is already in the historical catalogue. */
export function threePanelSquares(rectangles,firstNew,maxSide=518) {
  const byHeight=new Map(),byWidth=new Map(),byShape=new Map(),freshH=new Map(),fresh=[];
  const put=(map,key,x)=>{if(!map.has(key))map.set(key,[]);map.get(key).push(x);};
  const all=[];
  rectangles.forEach(([u,v,mask],i)=>{
    for(const [w,h] of u===v?[[u,v]]:[[u,v],[v,u]]){
      if(w>maxSide||h>maxSide)continue;
      const e={w,h,i,m:BigInt('0x'+mask)};
      all.push(e);put(byHeight,h,e);put(byWidth,w,e);put(byShape,w+'/'+h,e);
      if(i>=firstNew){fresh.push(e);put(freshH,h,e);}
    }
  });
  const square=new Map();let tested=0,physical=0;
  function emit(side,a,b,c,pos){
    tested++;if(a.m&b.m||a.m&c.m||b.m&c.m)return;
    physical++;const hex=(a.m|b.m|c.m).toString(16);
    if(!square.has(hex))square.set(hex,[hex,side,[a,b,c].map((e,j)=>[e.i,...pos[j],e.w,e.h])]);
  }
  // By symmetry take the single outer rectangle at the top.
  for(const a of all){const s=a.w, gap=s-a.h;if(gap<1)continue;
    for(const b of (a.i>=firstNew?byHeight:freshH).get(gap)||[]){
      if(b.w>=s||a.m&b.m)continue;
      for(const c of byShape.get((s-b.w)+'/'+gap)||[])
        emit(s,a,b,c,[[0,0],[0,a.h],[b.w,a.h]]);
    }
  }
  // When the two cuts are parallel, permute the three strips to put a new one first.
  for(const a of fresh){const s=a.w;if(a.h>=s)continue;
    for(const b of byWidth.get(s)||[]){const h=s-a.h-b.h;if(h<1||a.m&b.m)continue;
      for(const c of byShape.get(s+'/'+h)||[])emit(s,a,b,c,[[0,0],[0,a.h],[0,a.h+b.h]]);
    }
  }
  return {tested,physical,rows:[...square.values()]};
}
