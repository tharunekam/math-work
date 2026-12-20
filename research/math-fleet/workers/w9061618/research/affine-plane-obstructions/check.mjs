// Exact positive-difference enumeration for finite affine-plane Sidon obstructions.
function differences(points) {
  const edges = new Map();
  for (let j = 0; j < points.length; ++j) {
    for (let i = 0; i < j; ++i) {
      const d = points[j] - points[i];
      if (d <= 0n || edges.has(d)) throw Error("repeated positive difference");
      edges.set(d, [i,j]);
    }
  }
  return edges;
}

function plane(p) {
  const label = (x,y) => p*x+y;
  const lines = [];
  for (let c=0;c<p;++c) lines.push(Array.from({length:p}, (_,y)=>label(c,y)));
  for (let a=0;a<p;++a) for (let b=0;b<p;++b) {
    lines.push(Array.from({length:p}, (_,x)=>label(x,(a*x+b)%p)));
  }
  const unique = new Set();
  for (const line of lines) {
    if (line.length!==p) throw Error("line size");
    for (let j=0;j<p;++j) for (let i=0;i<j;++i) {
      const key = [line[j],line[i]].sort((a,b)=>a-b).join("-");
      if (unique.has(key)) throw Error("two lines share a pair");
      unique.add(key);
    }
  }
  const m = p*p;
  if (unique.size!==m*(m-1)/2 || lines.length!==p*(p+1)) throw Error("design");
  const P = Array.from({length:m},(_,i)=>1n<<BigInt(i));
  const old = differences(P);
  const B = 2n*P[m-1]+1n;
  const Q = [], groups = [];
  for (let i=0;i<lines.length;++i) {
    const anchor = B * 4n**BigInt(i);
    for (const u of lines[i].slice().sort((a,b)=>a-b)) {
      Q.push(anchor+P[u]); groups.push(i);
    }
  }
  // Add s-1 isolated blocks, using fresh anchors.
  for (let i=0;i<p;++i) {Q.push(B*4n**BigInt(lines.length+i));groups.push(lines.length+i);}
  const all = differences(Q);
  let conflicts=0;
  for (const [d,[i,j]] of all) {
    if (old.has(d)!==(groups[i]===groups[j])) throw Error("conflict not in its line");
    if (old.has(d)) ++conflicts;
  }
  const shift=Q.at(-1)+2n*P.at(-1)+1n;
  if (!(2n*P.at(-1)<P[0]+shift+Q[0] && P.at(-1)+shift+Q.at(-1)<2n*(shift+Q[0]))) throw Error("sum band");
  const s=p+1;
  const max=lines.length+p;
  if (conflicts!==old.size||Q.length!==m*s+s-1||max!==s*s-1) throw Error("maximum");
  return {p,m,s,lines:lines.length,upper:Q.length,maximum:max,forbidden:conflicts,checked_pairs:all.size};
}
const rows=[2,3,5,7,11].map(plane);
const report={rows,total_upper_pairs:rows.reduce((a,r)=>a+r.checked_pairs,0)};
console.log(JSON.stringify(report));
