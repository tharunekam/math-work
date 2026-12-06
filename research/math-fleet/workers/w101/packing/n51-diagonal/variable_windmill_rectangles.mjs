// Place four rectangles cyclically around a central rectangle. The enclosing
// dimensions follow from the matching equations. Every new inventory retains
// physical coordinates, which the caller can check independently.
export function newWindmillRectangles(pool, maxSide, maxTiles, limit=50000000) {
  const byWidth = new Map(), byHeight = new Map(), byShape = new Map();
  const key = (w,h) => w*(maxSide+1)+h;
  const seen = new Set(), added = [];
  function push(tab,k,v) {
    if (!tab.has(k)) tab.set(k,[]);
    tab.get(k).push(v);
  }
  for (const p of pool) {
    const mask = BigInt("0x"+p.m), n=p.T.length;
    seen.add(key(Math.min(p.w,p.h),Math.max(p.w,p.h))+"/"+p.m);
    const dirs = p.w===p.h ? [[p.w,p.h]] : [[p.w,p.h],[p.h,p.w]];
    for (const [w,h] of dirs) {
      const a={p,w,h,mask,n};
      push(byWidth,w,a);push(byHeight,h,a);push(byShape,key(w,h),a);
    }
  }
  const widths = [...byWidth.keys()].sort((a,b)=>a-b);
  let joins=0, compatible=0;
  function geometry(parts) {
    const out=[];
    for(const [v,x,y] of parts) for(let [k,u,z,w,h] of v.p.T) {
      if(v.w!==v.p.w)[u,z,w,h]=[z,u,h,w];
      out.push([k,x+u,y+z,w,h]);
    }
    return out;
  }
  for(const group of byShape.values()) for(const center of group) {
    const g=center.w,q=center.h;
    for(const c of widths) {
      if(c+g>=maxSide)break;
      const tops=byWidth.get(c+g);if(!tops)continue;
      for(const left of byWidth.get(c)) {
        const b=left.h-q;
        if(b<=0||(center.mask&left.mask)||center.n+left.n+3>maxTiles)continue;
        const lm=center.mask|left.mask;
        for(const top of tops) {
          const t=top.h, h=left.h+t, n=center.n+left.n+top.n;
          if(h>maxSide||(lm&top.mask)||n+2>maxTiles)continue;
          const tm=lm|top.mask;
          for(const right of byHeight.get(t+q)||[]) {
            const w=c+g+right.w;
            if(w>maxSide||n+right.n+1>maxTiles||(tm&right.mask))continue;
            const bottoms=byShape.get(key(g+right.w,b));if(!bottoms)continue;
            const rm=tm|right.mask;
            for(const bottom of bottoms) {
              if(++joins>limit)return {joins,compatible,limited:true,added};
              if((rm&bottom.mask)||n+right.n+bottom.n>maxTiles)continue;
              compatible++;
              const m=(rm|bottom.mask).toString(16), a=Math.min(w,h), d=Math.max(w,h), tag=key(a,d)+"/"+m;
              if(seen.has(tag))continue;
              seen.add(tag);
              let T=geometry([[left,0,0],[bottom,c,0],[right,c+g,b],[top,0,b+q],[center,c,b]]);
              if(w>h)T=T.map(([k,x,y,ww,hh])=>[k,y,x,hh,ww]);
              added.push({w:a,h:d,m,T});
            }
          }
        }
      }
    }
  }
  return {joins,compatible,limited:false,added};
}
