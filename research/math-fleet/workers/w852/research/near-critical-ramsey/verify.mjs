function graph(n, code) {
  const rows = Array(n).fill(0);
  let bit = 1;
  for (let i=0; i<n; i++) {
    for (let j=i+1; j<n; j++, bit*=2) {
      if (code & bit) { rows[i] |= 1<<j; rows[j] |= 1<<i; }
    }
  }
  return rows;
}

function cliqueTable(rows) {
  const result = new Uint8Array(1<<rows.length);
  for (let mask=1; mask<result.length; mask++) {
    const v = 31-Math.clz32(mask & -mask);
    const rest = mask & (mask-1);
    result[mask] = Math.max(result[rest], 1 + result[rest & rows[v]]);
  }
  return result;
}

function complement(rows) {
  const mask = (1<<rows.length)-1;
  return rows.map((row,i) => mask & ~(row | (1<<i)));
}

function allGraphs(n) {
  return Array.from({length: 2**(n*(n-1)/2)}, (_,i) => {
    const rows = graph(n,i);
    return {rows, clique: cliqueTable(rows), independent: cliqueTable(complement(rows))};
  });
}

function glue(left, right, a) {
  const n = left.length, m = right.length;
  const rightAll = ((1<<m)-1)<<n;
  return left.map((row,i) => (a & (1<<i)) ? row | rightAll : row)
    .concat(right.map(row => (row<<n) | a));
}

function maximumClique(rows, candidates=(1<<rows.length)-1) {
  // Enumerate cliques by their least vertex. This verifier uses a different
  // algorithm than the subset dynamic program for the two smaller graphs.
  let size=0;
  while (candidates) {
    const v = 31-Math.clz32(candidates & -candidates);
    candidates &= candidates-1;
    size = Math.max(size,1+maximumClique(rows,candidates & rows[v]));
  }
  return size;
}

function binaryRank(rows) {
  const basis = Array(rows.length).fill(0);
  let rank = 0;
  for (let row of rows) {
    while (row) {
      const pivot = 31-Math.clz32(row);
      if (basis[pivot]) row ^= basis[pivot];
      else { basis[pivot] = row; rank++; break; }
    }
  }
  return rank;
}

const graphs = Array.from({length: 6}, (_,n) => allGraphs(n));
let extensions=0, matrices=0;
for (let n=0; n<=5; n++) {
  const full = (1<<n)-1;
  for (const g of graphs[n]) {
    for (let a=0; a<=full; a++) {
      for (let m=0; m<=(n<=4 ? 4 : 3); m++) {
        for (const h of graphs[m]) {
          const result = glue(g.rows,h.rows,a), allH=(1<<m)-1;
          const cliqueBound = Math.max(g.clique[full],g.clique[a]+h.clique[allH]);
          const independentBound = Math.max(g.independent[full],g.independent[full^a]+h.independent[allH]);
          if (maximumClique(result)!==cliqueBound ||
              maximumClique(complement(result))!==independentBound) throw Error("Gluing failed");
          extensions++;
        }
      }
    }
  }
}
for (let n=0; n<=6; n++) {
  const full=(1<<n)-1;
  for (let code=0; code<2**(n*(n-1)/2); code++) {
    const rows=graph(n,code), red=cliqueTable(rows), blue=cliqueTable(complement(rows));
    for (let diagonal=0; diagonal<=full; diagonal++) {
      const rank=binaryRank(rows.map((row,i) => row | (diagonal & (1<<i))));
      const zeroCap=rank + Number(rank%2===0);
      if (red[full^diagonal]>zeroCap || blue[diagonal]>rank) throw Error("Rank cap failed");
      matrices++;
    }
  }
}
console.log(JSON.stringify({gluedGraphs:extensions,symmetricBinaryMatrices:matrices}));
