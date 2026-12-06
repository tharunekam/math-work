"use strict";

// Between any two fixed rectangle edges the free segment must be occupied
// by a subset of the movable tiles, with each width (or height) used at most
// once. A horizontal cross-section stays constant between fixed y events,
// and likewise for the vertical direction.
function makeSpanFilter(side, labels, pieces) {
  const lines=[];
  for(const axis of [0,1]){
    const intervals=pieces.map(p=>axis===0?{k:p.k,a:p.x,b:p.x+p.width,c:p.y,d:p.y+p.height}:
      {k:p.k,a:p.y,b:p.y+p.height,c:p.x,d:p.x+p.width});
    const events=[...new Set([0,...intervals.flatMap(p=>[p.c,p.d])])].filter(x=>x<side);
    const seen=new Set();
    for(const t of events){
      const line=intervals.filter(p=>p.c<=t&&t<p.d).sort((u,v)=>u.a-v.a);
      const key=line.map(p=>p.k+"/"+p.a+"/"+p.b).join(" ");
      if(!seen.has(key)){seen.add(key);lines.push(line);}
    }
  }
  const present=new Set(pieces.map(p=>p.k)),bound=(1n<<BigInt(side+1))-1n;
  const bit=Array.from({length:side+1},(_,i)=>1n<<BigInt(i));
  return function permits(removed) {
    let sums=1n;
    for(const k of labels)if(!present.has(k)||removed.has(k))
      sums=(sums|(sums<<BigInt(k))|(sums<<BigInt(k+1)))&bound;
    for(const line of lines){
      let end=0;
      for(const p of line)if(!removed.has(p.k)){
        if(p.a<end)throw Error("Overlapping fixed intervals");
        if(!(sums&bit[p.a-end]))return false;
        end=p.b;
      }
      if(!(sums&bit[side-end]))return false;
    }
    return true;
  };
}
module.exports={makeSpanFilter};
