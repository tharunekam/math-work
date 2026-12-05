// Run with node verify-columns.mjs. The functions use the upstream ordered adjacency.
function requireTrue(value, message) {
  if (!value) throw new Error(message);
}
function graph(d) {
  const m = 3 * d - 1;
  function mixed(p,t) {
    return ((t === 0 || t === 3) && p < d) ||
      ((t === 4 || t === 1) && d <= p && p < 2*d) ||
      ((t === 2 || t === 5) && 2*d <= p);
  }
  function exterior(a,b) {
    return (a < 6 && b < 6 && ((a+1)%6 === b || (b+1)%6 === a)) ||
      (a === 6 && [0,4,2,7].includes(b)) || (b === 6 && [0,4,2,7].includes(a)) ||
      (a === 7 && [3,1,5,6].includes(b)) || (b === 7 && [3,1,5,6].includes(a));
  }
  return Array.from({length:m+8}, (_,x) => Array.from({length:m+8}, (_,y) => {
    if (x < m && y < m) {
      const delta = (y+m-x)%m;
      return d <= delta && delta <= 2*d-1;
    }
    return x < m ? mixed(x,y-m) : y < m ? mixed(y,x-m) : exterior(x-m,y-m);
  }));
}
function embedding(d,columns) {
  const k = columns.length, n = 3*k-1, m = 3*d-1;
  return Array.from({length:n+8}, (_,p) => p < n ? d*Math.floor(p/k)+columns[p%k] : m+p-n);
}
function check() {
  const graphs = Array.from({length:34}, (_,d) => d >= 2 ? graph(d) : []);
  const comparisons = {subsequences:0, orderedPairs:0, colorWitnesses:0, coloredOrderedPairs:0};
  function test(d,columns) {
    const map = embedding(d,columns), g = graphs[columns.length], h = graphs[d];
    requireTrue(new Set(map).size === map.length && map.every(x => 0 <= x && x < h.length),'invalid injection');
    for (let x=0; x<map.length; x++) for (let y=0; y<map.length; y++) {
      requireTrue(g[x][y] === h[map[x]][map[y]], 'ordered induced-edge mismatch');
      comparisons.orderedPairs++;
    }
    comparisons.subsequences++;
  }
  for (let d=2; d<=10; d++) {
    for (let mask=0; mask < 2**d; mask++) {
      const columns = [...Array(d).keys()].filter(x => mask & (1 << x));
      if (columns.length >= 2) test(d,columns);
    }
  }
  for (let d=11; d<=33; d++) for (let a=0; a<d; a++) for(let b=a+1; b<d; b++) test(d,[a,b]);
  for (let d=2; d<=33; d++) {
    const h=graphs[d], m=3*d-1, ext=[1,0,1,2,0,2,2,1];
    const code = [...Array(h.length).keys()].map(x => x < d ? 0 : x < 2*d ? 1 : x < m ? -1 : ext[x-m]);
    requireTrue(code.filter(t => t === -1).length === d-1,'incorrect number of deletions');
    for(let x=0; x<h.length; x++) for(let y=0; y<h.length; y++) {
      if(code[x]<0 || code[y]<0) continue;
      requireTrue(!h[x][y] || code[x] !== code[y], 'improper displayed coloring');
      comparisons.coloredOrderedPairs++;
    }
    comparisons.colorWitnesses++;
  }
  return comparisons;
}
console.log(JSON.stringify(check(),null,2));
