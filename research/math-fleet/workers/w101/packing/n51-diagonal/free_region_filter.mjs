// A freed region is a union of whole source cells. Every free run on a
// representative row or column must be a sum of distinct remaining widths.
// Its edge-connected components also have areas equal to sums of available
// tile areas, restricted by the component bounding box. The checks are
// necessary for an arbitrary new arrangement within the freed region.
export function makeFreeRegionFilter(side,source) {
  const patterns=[],seen=new Set(),neighbors=source.map(()=>[]);
  for(const [axis,perp] of [[1,2],[2,1]]){
    const starts=[...new Set(source.map(t=>t[perp]))];
    for(const line of starts){
      const parts=source.filter(t=>t[perp]<=line&&line<t[perp]+t[perp+2])
        .sort((a,b)=>a[axis]-b[axis]).map(t=>[t[0],t[axis+2]]);
      const key=parts.join("/");
      if(!seen.has(key)){seen.add(key);patterns.push(parts);}
    }
  }
  for(let i=0;i<source.length;i++)for(let j=0;j<i;j++){
    const [,x,y,w,h]=source[i],[,a,b,c,d]=source[j];
    if(((x+w===a||a+c===x)&&y<b+d&&b<y+h)||((y+h===b||b+d===y)&&x<a+c&&a<x+w)){
      neighbors[i].push(j);neighbors[j].push(i);
    }
  }
  return function possible(freeSource,available) {
    let lengths=1n;
    for(const k of available)lengths|=(lengths<<BigInt(k))|(lengths<<BigInt(k+1));
    for(const pieces of patterns){
      let run=0;
      for(const [k,w] of pieces){
        if(freeSource.has(k))run+=w;
        else if(run){
          if(!(lengths&(1n<<BigInt(run))))return false;
          run=0;
        }
      }
      if(run&&!(lengths&(1n<<BigInt(run))))return false;
    }
    const visited=new Set();
    for(let i=0;i<source.length;i++){
      if(visited.has(i)||!freeSource.has(source[i][0]))continue;
      const stack=[i];visited.add(i);
      let area=0,checkerboard=0,x0=side,y0=side,x1=0,y1=0;
      while(stack.length){
        const j=stack.pop(),[,x,y,w,h]=source[j];
        area+=w*h;
        if(w%2&&h%2)checkerboard+=(x+y)%2?-1:1;
        x0=Math.min(x,x0);x1=Math.max(x+w,x1);
        y0=Math.min(y,y0);y1=Math.max(y+h,y1);
        for(const k of neighbors[j])if(!visited.has(k)&&freeSource.has(source[k][0])){
          visited.add(k);stack.push(k);
        }
      }
      if(area%2||checkerboard!==0)return false;
      let sums=1n;const target=1n<<BigInt(area/2),cap=(target<<1n)-1n;
      for(const k of available){
        if(!((k<=x1-x0&&k+1<=y1-y0)||(k+1<=x1-x0&&k<=y1-y0)))continue;
        const a=k*(k+1)/2;
        if(a<=area/2)sums=(sums|(sums<<BigInt(a)))&cap;
      }
      if(!(sums&target))return false;
    }
    return true;
  };
}

// Represent every initially unoccupied cell by a rectangle tagged 0, which
// never becomes a fixed tile. Identical free runs in adjacent horizontal
// bands are merged. No fabricated tile is admitted to the packing search.
export function addFreeRegions(side,partial) {
  const levels=[...new Set([0,side,...partial.flatMap(t=>[t[2],t[2]+t[4]])])].sort((a,b)=>a-b);
  const result=partial.map(t=>t.slice());
  let old=new Map(), gapArea=0;
  for(let i=0;i+1<levels.length;i++){
    const y=levels[i],dy=levels[i+1]-y;
    const spans=partial.filter(t=>t[2]<=y&&y<t[2]+t[4]).map(t=>[t[1],t[1]+t[3]])
      .sort((a,b)=>a[0]-b[0]);
    spans.push([side,side]);
    let position=0;const current=new Map();
    for(const [left,right] of spans){
      if(left<position||right>side)throw Error("invalid partial geometry");
      if(left>position){
        const key=position+"/"+left,w=left-position;
        let rect=old.get(key);
        if(rect)rect[4]+=dy;
        else {rect=[0,position,y,w,dy];result.push(rect);}
        current.set(key,rect);gapArea+=w*dy;
      }
      position=right;
    }
    old=current;
  }
  if(gapArea+partial.reduce((s,t)=>s+t[3]*t[4],0)!==side*side)throw Error("uncovered area mismatch");
  return result;
}
