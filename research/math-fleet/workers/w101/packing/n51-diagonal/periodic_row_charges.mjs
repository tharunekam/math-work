// Center the number of occupied cells in one row residue at the tile area.
// A pending tile can choose an orientation and a start residue independently.
// The actual started rectangles have known vertical projection, so each of
// the p prescribed row totals must be attainable from the remaining tiles.
export function makePeriodicRows(labels, side, periods=[3,4,5,7]) {
  const filters = periods.map(p => {
    if (!Number.isSafeInteger(p) || p<2 || p>16) throw Error("Unsupported period");
    const modes=labels.map(k=>{
      const options=new Set();
      for (const [w,h] of [[k,k+1],[k+1,k]]) {
        const tail=h%p;
        if (!tail) options.add(0);
        else {options.add(-tail*w);options.add((p-tail)*w);}
      }
      return [...options];
    });
    const offset=-modes.reduce((a,ds)=>a+Math.min(...ds),0);
    const cache=new Map([[0,1n<<BigInt(offset)]]);
    function pending(mask) {
      const known=cache.get(mask);
      if (known!==undefined) return known;
      const b=mask&-mask, j=31-Math.clz32(b), smaller=pending(mask^b);
      let bits=0n;
      for (const shift of modes[j]) bits|=smaller<<BigInt(shift);
      if (cache.size>60000) {cache.clear();cache.set(0,1n<<BigInt(offset));}
      cache.set(mask,bits);
      return bits;
    }
    const target=Array.from({length:p},(_,c)=>side*(p*Number(c<side%p)-side%p));
    return {p,target,offset,pending};
  });
  return function feasible(remaining,_fixedX,_fixedY,_line,trace) {
    for (const {p,target,offset,pending} of filters) {
      const actual=target.slice();
      for (const [,y,w,h] of trace) {
        const tail=h%p;
        if (!tail) continue;
        const start=y%p;
        for (let c=0;c<p;c++) actual[c]-=w*(p*Number((c-start+p)%p<tail)-tail);
      }
      const bits=pending(remaining);
      for (const charge of actual) {
        const i=offset+charge;
        if(i<0 || !(bits&(1n<<BigInt(i))))return false;
      }
    }
    return true;
  };
}
