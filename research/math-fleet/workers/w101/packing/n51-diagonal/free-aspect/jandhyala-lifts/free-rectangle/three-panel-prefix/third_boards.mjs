/** Enumerate a prescribed prefix from two catalogue squares and a square made
 * from the unused oblongs. The residual only passes necessary conditions here. */
export function thirdBoards(n, sized, maxCount=18) {
  const area=n*(n+1)*(n+2)/3, full=(1n<<BigInt(n))-1n;
  const bySide=new Map(), known=new Set();
  for(const [hex,last,side,count] of sized) {
    if(last>n) continue;
    const inv=BigInt('0x'+hex);
    if(!bySide.has(side)) bySide.set(side,[]);
    bySide.get(side).push({inv,hex,count});
    known.add(inv);
  }
  const results=new Map(), sides=[...bySide.keys()].sort((a,b)=>a-b);
  let sideTriples=0, pairs=0, disjoint=0, bounds=0;
  for(const a of sides) for(const b of sides) {
    if(b<a) continue;
    const c=Math.sqrt(area-a*a-b*b);
    if(!Number.isInteger(c)||c<=0||c%2) continue;
    sideTriples++;
    const left=bySide.get(a),right=bySide.get(b);
    for(let i=0;i<left.length;i++) {
      const x=left[i];
      for(let j=a===b?i+1:0;j<right.length;j++) {
        const y=right[j], qty=n-x.count-y.count;
        if(qty<=0||qty>maxCount) continue;
        pairs++;
        if(x.inv&y.inv) continue;
        disjoint++;
        const residual=full^x.inv^y.inv, high=residual.toString(2).length;
        if(high+1>c) continue;
        const rest=residual^(1n<<BigInt(high-1));
        if(rest&&high+rest.toString(2).length>c) continue;
        bounds++;
        if(!results.has(residual)) results.set(residual,[
          residual.toString(16),c,qty,a,x.hex,b,y.hex,known.has(residual)]);
      }
    }
  }
  return {n,maxCount,sideTriples,pairs,disjoint,bounds,
    candidates:[...results.values()].sort((a,b)=>a[2]-b[2]||a[1]-b[1]||a[0].localeCompare(b[0]))};
}
