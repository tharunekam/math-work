/** Find five previously tiled, disjoint rectangles covering a prescribed
 * rectangular panel. The cyclic outer order is left, bottom, right, top.
 * The centre has dimensions top.width-left.width by right.height-top.height.
 * Output carries original donor indices and an explicit physical position. */
export function rectangularWindmillIndex(rows){
  const all=[],byHeight=new Map,byWidth=new Map,byShape=new Map;
  function add(map,key,p){if(!map.has(key))map.set(key,[]);map.get(key).push(p);}
  for(let i=0;i<rows.length;i++){
    const [a,b,word]=rows[i],mask=BigInt('0x'+word);
    for(const [w,h] of a===b?[[a,b]]:[[a,b],[b,a]]){
      const p={i,w,h,mask};all.push(p);add(byHeight,h,p);add(byWidth,w,p);add(byShape,w+'/'+h,p);
    }
  }
  return function solve(w,h,raw,mandatory=0n) {
    const available=typeof raw==='bigint'?raw:BigInt('0x'+raw),answers=new Map;
    const eligible=p=>(p.mask&available)===p.mask;
    let contacts=0,joins=0;
    for(const l of all){
      if(l.w>=w||l.h>=h||!eligible(l))continue;
      for(const t of byHeight.get(h-l.h)??[]){
        if(t.w<=l.w||t.w>=w||!eligible(t)||(l.mask&t.mask))continue;
        const r=w-t.w,midW=t.w-l.w,usedLT=l.mask|t.mask;
        for(const d of byWidth.get(r)??[]){
          const midH=d.h-t.h,lower=h-d.h;
          if(midH<=0||lower<=0||!eligible(d)||(usedLT&d.mask))continue;
          const small=byShape.get(midW+'/'+midH),base=byShape.get((w-l.w)+'/'+lower);
          if(!small||!base)continue;
          contacts++;const used=usedLT|d.mask;
          for(const m of small){
            if(!eligible(m)||(used&m.mask))continue;
            for(const b of base){
              if(!eligible(b)||((used|m.mask)&b.mask))continue;
              joins++;const mask=used|m.mask|b.mask;
              if((mask&mandatory)!==mandatory||answers.has(mask))continue;
              const panels=[[l,0,0],[b,l.w,0],[d,t.w,lower],[t,0,l.h],[m,l.w,lower]]
                .map(([p,x,y])=>[p.i,x,y,p.w,p.h]);
              if(panels.reduce((a,p)=>a+p[3]*p[4],0)!==w*h)throw Error('area mismatch');
              answers.set(mask,{mask:mask.toString(16),panels});
            }
          }
        }
      }
    }
    return {contacts,joins,answers:[...answers.values()]};
  };
}
