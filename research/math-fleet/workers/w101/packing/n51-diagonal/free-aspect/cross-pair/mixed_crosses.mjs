function canonicalDonor(row) {
  const W=row.width,H=row.height,rects=row.tiles;
  let area=0,mask=0n;
  for(const [i,[k,x,y,w,h]] of rects.entries()) {
    if(k<1||Math.min(w,h)!==k||Math.abs(w-h)!==1||x<0||y<0||x+w>W||y+h>H||
       rects.slice(0,i).some(([,X,Y,a,b])=>x<X+a&&X<x+w&&y<Y+b&&Y<y+h))
      throw Error("Invalid original rectangular donor");
    const bit=1n<<BigInt(k-1); if(mask&bit)throw Error("Repeated donor label");
    mask|=bit;area+=w*h;
  }
  if(area!==W*H||mask!==BigInt("0x"+row.mask))throw Error("Incorrect donor certificate");
  return W<=H?{u:W,v:H,mask,rects}:{u:H,v:W,mask,rects:rects.map(([k,x,y,w,h])=>[k,y,x,h,w])};
}
function mixedCrosses(index, donors, maximumLabel, visit) {
  let checked=0,placements=0,eligible=0,tested=0,compatible=0;
  const processed=new Set();
  for(const [file,rows] of donors.entries())for(const [pos,row] of rows.entries()) {
    checked++;
    const box=canonicalDonor(row);
    if(box.u===box.v||box.v>maximumLabel+1||box.mask>>BigInt(maximumLabel))continue;
    const id=box.u+","+box.v+","+row.mask;
    if(processed.has(id))continue;
    processed.add(id);placements++;
    for(const small of [true,false]) {
      const u=box.u-(small?0:1),v=box.v-(small?0:1);
      if(u<1||v>maximumLabel||(u+v)%2!==1)continue;
      const bits=(1n<<BigInt(u-1))|(1n<<BigInt(v-1));
      if(box.mask&bits)continue;
      const target=index.bins.get((u+(small?1:0))+","+(v+(small?1:0)));
      if(!target)continue;eligible++;
      for(const [other,src] of target) {
        if(other&bits)continue;tested++;
        if(other&box.mask)continue;compatible++;
        visit(other|box.mask|bits,u,v,file,pos,small,src,box);
      }
    }
  }
  return {checked,placements,eligible,tested,compatible};
}
export {canonicalDonor,mixedCrosses};
