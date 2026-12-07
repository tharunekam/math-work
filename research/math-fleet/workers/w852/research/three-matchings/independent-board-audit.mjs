// Three independent row labels and three independent column labels of the fixed
// third matching can be renamed 0,1,2. Nine labels per side suffice for nine edges.
function certifyThreeMatchings(n) {
  const cells = Array.from({length: n*n}, (_, i) => i);
  const diagonal = [0, n+1, 2*n+2];
  function disjoint(x, y) {
    return Math.floor(x/n) !== Math.floor(y/n) && x % n !== y % n;
  }
  function triples(pool, inspect) {
    for (let i = 0; i < pool.length; i++) {
      const x = pool[i];
      for (let j = i + 1; j < pool.length; j++) {
        const y = pool[j];
        if (!disjoint(x,y)) continue;
        for (let k = j + 1; k < pool.length; k++) {
          const z = pool[k];
          if (disjoint(x,z) && disjoint(y,z)) inspect(x,y,z);
        }
      }
    }
  }
  const completion = cells.map(x => Uint8Array.from(cells, y =>
    Number(disjoint(x,y) && diagonal.some(z => disjoint(x,z) && disjoint(y,z)))));
  const exceptions = [];
  let firstMatchings = 0, searchVolume = 0;
  triples(cells, (x,y,z) => {
    firstMatchings++;
    const candidates = cells.filter(w => !completion[x][w] && !completion[y][w] && !completion[z][w]);
    searchVolume += candidates.length;
    triples(candidates, (j,k,l) => exceptions.push([[x,y,z], [j,k,l], diagonal]));
  });
  const expected = n*(n-1)*(n-2)/6;
  if (firstMatchings !== 6*expected*expected) throw Error("Missing first matching");
  if (exceptions.length !== 6) throw Error("Unexpected obstruction count");
  for (const colors of exceptions) {
    if (new Set(colors.map(v => v.join(","))).size !== 2) throw Error("Distinct obstruction");
    if (colors.some(cl => cl.some(w => w % n >= 3 || Math.floor(w/n) >= 3))) throw Error("Outside cell");
    const frequencies = new Map();
    for (const cl of colors) frequencies.set(cl.join(","), (frequencies.get(cl.join(",")) || 0) + 1);
    const repeated = [...frequencies].find(([,count]) => count === 2)[0].split(",").map(Number);
    const other = colors.find(cl => cl.join(",") !== repeated.join(","));
    if (repeated.some(w => other.includes(w))) throw Error("The third matching shares an edge");
  }
  return {side: n, matchingCount: firstMatchings, orderedPairs: firstMatchings**2,
    cellsAfterElimination: searchVolume, obstructions: exceptions};
}

const summary = Array.from({length: 7}, (_, j) => certifyThreeMatchings(j + 3));
console.log(JSON.stringify(summary, null, 2));
