export function tabulateStripSquares(geometry,N,visit) {
  const bins=new Map(),widthsByHeight=new Map(),masks=geometry.map(r=>BigInt("0x"+r[2]));
  for(const [i,[u,v]] of geometry.entries()){
    if(masks[i]>>BigInt(N))continue;
    for(const [w,h] of u===v?[[u,v]]:[[u,v],[v,u]]){
      const key=w+","+h;
      if(!bins.has(key)){
        bins.set(key,[]);if(!widthsByHeight.has(h))widthsByHeight.set(h,[]);widthsByHeight.get(h).push(w);
      }
      bins.get(key).push(i);
    }
  }
  let shapePairs=0,pairChecks=0,shapeTriples=0,stripPairs=0,triples=0,hits=0;
  for(const [key,anchors] of bins){
    const [side,H]=key.split(",").map(Number);
    if(side%2||H>=side)continue;
    const h=side-H,one=bins.get(side+","+h);
    if(one&&H<=h){
      shapePairs++;
      for(const i of anchors)for(const j of one){
        if(i===j||H===h&&j<i)continue;
        pairChecks++;if(masks[i]&masks[j])continue;
        hits++;visit(masks[i]|masks[j],side,i,j,-1);
      }
    }
    for(const w of widthsByHeight.get(h)||[]){
      if(2*w>side)continue;
      const left=bins.get(w+","+h),right=bins.get((side-w)+","+h);if(!right)continue;
      shapeTriples++;
      for(const i of left)for(const j of right){
        if(i===j||2*w===side&&j<i)continue;
        stripPairs++;if(masks[i]&masks[j])continue;
        const m=masks[i]|masks[j];
        for(const a of anchors){
          triples++;if(m&masks[a])continue;hits++;visit(m|masks[a],side,a,i,j);
        }
      }
    }
  }
  return {shapePairs,pairChecks,shapeTriples,stripPairs,triples,hits};
}

export function replayStripSquare(side,rectangles) {
  function turn(p) {
    return {w:p.h,h:p.w,T:p.T.map(([k,x,y,w,h])=>[k,y,x,h,w])};
  }
  const a=rectangles[0].w===side?rectangles[0]:turn(rectangles[0]), gap=side-a.h;
  if(a.w!==side||gap<1)throw Error("Invalid anchor size");
  const pieces=a.T.slice();let left=0;
  for(const p of rectangles.slice(1)) {
    const q=p.h===gap?p:turn(p);if(q.h!==gap)throw Error("Wrong strip height");
    pieces.push(...q.T.map(([k,x,y,w,h])=>[k,x+left,y+a.h,w,h]));left+=q.w;
  }
  if(left!==side)throw Error("Incorrect strip width");
  let mask=0n,area=0;
  for(const [i,[k,x,y,w,h]]of pieces.entries()){
    const bit=1n<<BigInt(k-1);
    if((mask&bit)||k<1||Math.min(w,h)!==k||Math.abs(w-h)!==1||x<0||y<0||x+w>side||y+h>side||
       pieces.slice(0,i).some(([,u,v,c,d])=>x<u+c&&u<x+w&&y<v+d&&v<y+h))throw Error("Invalid square reconstruction");
    mask|=bit;area+=w*h;
  }
  if(area!==side*side)throw Error("Incomplete square area");
  return {side,mask:mask.toString(16),tiles:pieces};
}
