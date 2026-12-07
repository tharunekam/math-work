/** A width released before the shortest remaining rectangle can finish
 * must be supplied entirely by rectangles starting at that same event.
 * Distinct events in this window therefore require disjoint labels. */
export function earlyWidths(ks, cap=64, directions=null) {
  const widths=ks.map((k,i)=>directions?directions[i].map(d=>d[0]):[k,k+1]);
  const stats={single:0,disjoint:0,unknown:0,tested:0,nodes:0};
  function apply(y,remaining,end,can) {
    if(!remaining)return true;
    const span=ks[31-Math.clz32(remaining)],gaps=[];
    for(let t=y;t<Math.min(end.length-1,y+span);t++)if(end[t]) {
      const g=end[t];
      if(!can(remaining,g)){stats.single++;return false;}
      gaps.push(g);
    }
    if(gaps.length<2)return true;
    gaps.sort((a,b)=>a-b);stats.tested++;
    let steps=0,limited=false;
    function allocate(group,gap,rem,start) {
      if(++steps>cap){limited=true;return true;}
      if(!gap) {
        if(group+1===gaps.length)return true;
        return allocate(group+1,gaps[group+1],rem,0);
      }
      if(start>=ks.length||!can(rem&(-1<<start),gap))return false;
      if(group===gaps.length-1)return true;
      for(let bits=rem&(-1<<start);bits;bits&=bits-1) {
        const bit=bits&-bits,i=31-Math.clz32(bit);
        for(const w of widths[i])if(w<=gap&&allocate(group,gap-w,rem^bit,i+1))return true;
      }
      return false;
    }
    const ok=allocate(0,gaps[0],remaining,0);
    stats.nodes+=steps;if(!ok)stats.disjoint++;else if(limited)stats.unknown++;
    return ok;
  }
  return {apply,stats};
}
