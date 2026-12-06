/** Grid positions supported by a complete line across a tiled square.
 * Every rectangle crossing the line lies either entirely to the left or
 * entirely to the right of the chosen rectangle. Its index can be used
 * only once, even if it admits both side lengths.
 */
export function supportedAxisStarts(side, lengths, omitted, width) {
  const gap=side-width;
  if(gap<0)return 0n;
  const total=Array(gap+1).fill(0n);total[0]=1n;
  for(let i=0;i<lengths.length;i++){
    if(i===omitted)continue;
    for(let t=gap;t>0;t--){
      let options=0n;
      for(const v of lengths[i]){
        if(v>t)continue;
        const prior=total[t-v];
        options|=prior|(prior<<BigInt(v));
      }
      total[t]|=options;
    }
  }
  return total[gap];
}

/** The resulting two tables reflect all known orientation restrictions.
 * Bit p is present exactly when the rectangle may start at p on that axis
 * in some consistent full one-dimensional line. The orthogonal coordinates
 * of the other rectangles are deliberately free.
 */
export function lineStartFactory(side, boxes, directions) {
  const axes=[[],[]];
  for(let axis=0;axis<2;axis++){
    const lengths=directions.map(ls=>[...new Set(ls.map(p=>p[axis]))]);
    for(let i=0;i<boxes.length;i++){
      const byLength=new Map;
      for(const v of lengths[i])byLength.set(v,supportedAxisStarts(side,lengths,i,v));
      axes[axis].push(byLength);
    }
  }
  return {
    axes,
    permits(axis,i,width,start){
      const bits=axes[axis][i].get(width);
      return bits!==undefined && start>=0 && Boolean((bits>>BigInt(start))&1n);
    }
  };
}
