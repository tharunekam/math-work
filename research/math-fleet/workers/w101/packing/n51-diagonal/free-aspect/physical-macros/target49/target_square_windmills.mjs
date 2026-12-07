// Exact positive construction: one non-slicing five-rectangle pinwheel closing
// to a square. Under quarter-turn symmetry, a requested label can occur in the
// top arm or in the center. Rectangles already have disjoint integral domino
// inventories. Complete square witnesses are revalidated after composition.
export function targetDominoWindmills(rows, geometry, targetLabel, sideBound, maximumPairs=100000000) {
 const bit=1n<<BigInt(targetLabel-1),forms=[],bySize=new Map(),byHeight=new Map(),byWidth=new Map(),out=new Map();
 function push(map,key,form){if(!map.has(key))map.set(key,[]);map.get(key).push(form);}
 for(let i=0;i<rows.length;i++){const p=rows[i],mask=p.mask;
  for(const [w,h] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
   const e={i,w,h,mask};forms.push(e);push(bySize,w+','+h,e);push(byHeight,h,e);push(byWidth,w,e);}}
 forms.sort((a,b)=>Number(!!(b.mask&bit))-Number(!!(a.mask&bit)));
 const targetWidth=new Map();for(const f of forms)if(f.mask&bit)push(targetWidth,f.w,f);
 const empty=[],widthWithTarget=new Set(forms.filter(t=>t.mask&bit).map(t=>t.w));
 let pairs=0,found=0,partial=false;
 function attach(f,x,y){return geometry(f.i).map(([k,a,b,w,h])=>rows[f.i].w===f.w?[k,x+a,y+b,w,h]:[k,x+b,y+a,h,w]);}
 function collect(S,mask,top,left,center,right,bottom){
  found++;const key=mask.toString(16);if(out.has(key))return;
  const t=top.h,l=left.h,c=left.w,a=top.w,q=center.h;
  const tiles=[...attach(top,0,l),...attach(left,0,0),...attach(center,c,l-q),...attach(right,a,l-q),...attach(bottom,c,0)];
  const grid=new Uint8Array(S*S);let checked=0n;for(const [k,x,y,w,h] of tiles){
   const b=1n<<BigInt(k-1);if(checked&b||Math.min(w,h)!==k||Math.max(w,h)!==2*k||x<0||y<0||x+w>S||y+h>S)throw Error('invalid windmill domino');checked|=b;
   for(let u=x;u<x+w;u++)for(let v=y;v<y+h;v++)if(grid[u+S*v]++)throw Error('overlapping windmill');}
  if(checked!==mask||grid.some(v=>v!==1))throw Error('incomplete windmill');
  out.set(key,{side:S,mask:key,tiles});
 }
 outer:for(const top of forms){const has=!!(top.mask&bit),a=top.w,t=top.h;
  for(let S=Math.max(a,t)+1;S<=sideBound;S++){const l=S-t,rr=S-a;
   for(const left of byHeight.get(l)??empty){const c=left.w;
    if(c>=a||left.mask&top.mask||(!has&&!widthWithTarget.has(a-c)))continue;
    const m=left.mask|top.mask;
    for(const center of (has?byWidth:targetWidth).get(a-c)??empty){if(++pairs>maximumPairs){partial=true;break outer;}
     const q=center.h;if(q>=l||m&center.mask||(!has&&!(center.mask&bit)))continue;
     const mr=m|center.mask,R=bySize.get(rr+','+(t+q)),B=bySize.get((S-c)+','+(l-q));if(!R||!B)continue;
     for(const right of R){if(mr&right.mask)continue;const full=mr|right.mask;
      for(const bottom of B){if(!(full&bottom.mask))collect(S,full|bottom.mask,top,left,center,right,bottom);}}
    }
   }
  }
 }
 return {targetLabel,sideBound,rectangles:rows.length,pairs,partial,geometricRealizations:found,boards:[...out.values()]};
}
