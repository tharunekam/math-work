/** Transfer a sequence-pair floorplan between two prescribed oblong inventories.
 * Match sorted dimensions by dynamic programming; gaps accommodate different orders.
 * Insert each unmatched tile at the pair of ranks and orientation giving the
 * least total outside area after bottom-left compaction.
 */
export function transferFloorplan(donor, target, side) {
  const old = donor.labels, n = target.length, m = old.length;
  const inf = Number.POSITIVE_INFINITY;
  const costs = Array.from({length:m+1}, () => new Float64Array(n+1).fill(inf));
  const previous = Array.from({length:m+1}, () => new Int8Array(n+1));
  costs[0][0] = 0;
  function relax(i, j, v, mode) {
    if (v < costs[i][j]) { costs[i][j] = v; previous[i][j] = mode; }
  }
  for (let i=0;i<=m;i++) for (let j=0;j<=n;j++) {
    const v = costs[i][j];
    if (!Number.isFinite(v)) continue;
    if (i<m && j<n) relax(i+1,j+1,v+(old[i]/donor.side-target[j]/side)**2,1);
    if (m>n && i<m) relax(i+1,j,v+0.15*(old[i]/donor.side)**2,2);
    if (n>m && j<n) relax(i,j+1,v+0.15*(target[j]/side)**2,3);
  }
  const map = new Int16Array(m).fill(-1), flags = new Int8Array(n), missing=[];
  for (let i=m,j=n; i||j;) {
    switch(previous[i][j]) {
    case 1: i--; j--; map[i]=j; flags[j]=donor.flags[i]; break;
    case 2: i--; break;
    case 3: missing.push(--j); break;
    default: throw Error("broken matching trace");
    }
  }
  let A=donor.A.filter(i=>map[i]>=0).map(i=>map[i]);
  let B=donor.B.filter(i=>map[i]>=0).map(i=>map[i]);
  const x=new Int32Array(n), y=new Int32Array(n), rank=new Int16Array(n);
  function evaluate(a,b) {
    for(let p=0;p<b.length;p++)rank[b[p]]=p;
    let width=0,height=0,outside=0;
    for(let p=0;p<a.length;p++) {
      const t=a[p],w=target[t]+flags[t],h=target[t]+1-flags[t];
      let left=0,lower=0;
      for(let q=0;q<p;q++) {
        const u=a[q];
        if(rank[u]<rank[t])left=Math.max(left,x[u]);else lower=Math.max(lower,y[u]);
      }
      x[t]=left+w; y[t]=lower+h;
      width=Math.max(width,x[t]); height=Math.max(height,y[t]);
      outside+=w*h-Math.max(0,Math.min(w,side-left))*Math.max(0,Math.min(h,side-lower));
    }
    return [outside+0.001*(Math.max(width-side,0)+Math.max(height-side,0)),width,height];
  }
  for(const t of missing) {
    let best=inf,saveA,saveB,saveFlag;
    for(let ai=0;ai<=A.length;ai++) {
      const a=A.slice();a.splice(ai,0,t);
      for(let bi=0;bi<=B.length;bi++) {
        const b=B.slice();b.splice(bi,0,t);
        for(const flag of [0,1]) {
          flags[t]=flag;const [value]=evaluate(a,b);
          if(value<best){best=value;saveA=a;saveB=b;saveFlag=flag;}
        }
      }
    }
    flags[t]=saveFlag; A=saveA; B=saveB;
  }
  const [cost,width,height]=evaluate(A,B);
  const placements=target.map((k,t)=>[k,x[t]-k-flags[t],y[t]-k-1+flags[t],k+flags[t],k+1-flags[t]]);
  return {cost,width,height,A,B,flags:Array.from(flags),placements};
}
