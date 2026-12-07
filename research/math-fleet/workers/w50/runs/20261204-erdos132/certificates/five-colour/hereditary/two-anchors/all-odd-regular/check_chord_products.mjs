// Integer-coordinate tests for the unnormalized complex product relation.
export function check(limit=160) {
  const circles=new Map();
  for(let i=-limit;i<=limit;i++)for(let j=-limit;j<=limit;j++) {
    const q=i*i+j*j;
    if(q===0||q>limit*limit)continue;
    if(!circles.has(q))circles.set(q,[]);
    circles.get(q).push([i,j]);
  }
  let sites=0,chordPairs=0,pins=0,largest=0;
  for(const pts of circles.values()) {
    sites+=pts.length;largest=Math.max(largest,pts.length);
    for(const [a,b] of pts) {
      const rows=new Map();pins++;
      for(const [c,d] of pts) {
        if(c===a&&d===b)continue;
        const dist=(a-c)**2+(b-d)**2;
        let row=rows.get(dist);
        if(!row){rows.set(dist,[[c,d]]);continue}
        if(row.length!==1)throw Error('third equal-chord endpoint');
        const [e,f]=row[0];
        if(c*e-d*f!==a*a-b*b||c*f+d*e!==2*a*b)throw Error('bad circle chord product');
        row.push([c,d]);chordPairs++;
      }
    }
  }
  return {coordinate_limit:limit,range:'all nonzero integer points of squared norm <= limit^2',circles:circles.size,sites,pins,largest_circle:largest,equal_chord_pairs:chordPairs};
}
if (typeof process!=='undefined' && process.argv[1]?.endsWith('check_chord_products.mjs')) console.log(JSON.stringify(check(),null,2));
