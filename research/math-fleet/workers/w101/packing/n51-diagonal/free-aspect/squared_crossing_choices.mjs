// At a four-way corner of a squared dissection a rectangle subdivision can
// keep either the vertical or the horizontal sides at the same coordinate.
// Try each explicit choice, then run the ordinary integral lift checker and
// its cell-area, bounds, uniqueness and disjoint-interior tests.
export function crossingChoices(tiles) {
  const corners=new Map();
  for(const [,x,y,width,height] of tiles) {
    for(const column of [x,x+width]) for(const row of [y,y+height]) {
      const key=column+","+row;
      corners.set(key,(corners.get(key)||0)+1);
    }
  }
  const points=Array.from(corners).filter(([,count])=>count===4).map(([point])=>point).sort();
  if(points.length>12) throw Error("Too many independent crossing choices");
  return Array.from({length:2**points.length},(_,choice)=>
    new Map(points.map((point,i)=>[point,(choice>>i)&1])));
}
