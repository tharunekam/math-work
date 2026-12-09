'use strict';
const {graphOrbits, coverAtMost} = require('./diameter-blocks.cjs');

// The vertices are the complete diameter-endpoint set, in strict convex order.
// Applying the resulting exclusions requires D^2 <= 2 L^2.
function contactPairs(n, diameters) {
  const neighbors = Array.from({length:n}, () => []);
  for (const [a,b] of diameters) {
    neighbors[a].push(b);
    neighbors[b].push(a);
  }
  const allowed = [], rejected = [];
  for (let a=0; a<n; a++) for (let c=a+1; c<n; c++) {
    const side = vertex => a < vertex && vertex < c;
    let witness = null;
    for (const [first,last] of [[a,c],[c,a]]) {
      for (const mate of neighbors[first]) {
        if (mate === last || neighbors[last].includes(mate)) continue;
        for (const middle of neighbors[mate]) {
          if (middle === a || middle === c) continue;
          if (side(middle) !== side(mate)) {
            witness = {first,last,mate,middle};
          }
        }
      }
    }
    const common = neighbors[a].some(v => neighbors[c].includes(v));
    if (witness) rejected.push({pair:[a,c],witness});
    else allowed.push({pair:[a,c],common});
  }
  return {
    allowed,
    rejected,
    noncommon:allowed.filter(pair => !pair.common).length
  };
}

function run() {
  const graphs = graphOrbits(12,9,11), rows = [];
  for (let i=0; i<graphs.length; i++) {
    if (coverAtMost(graphs[i],5)) continue;
    const result = contactPairs(12,graphs[i]);
    const minimumOldL = 6-Math.floor(Math.min(7,result.noncommon)/2);
    rows.push({i,diameters:graphs[i].length,minimumOldL,...result});
  }
  if (rows.length !== 40) throw Error('incomplete cover-six universe');
  const trees = rows.filter(row => row.diameters === 11);
  if (trees.length !== 10) throw Error('incomplete eleven-edge tree count');
  for (const row of trees) {
    const pairs = row.allowed.filter(pair => !pair.common).map(pair => pair.pair);
    if (JSON.stringify(pairs) !== '[[0,1],[6,7]]' || row.minimumOldL !== 5) {
      throw Error('unexpected non-common-mate pair census ' + row.i);
    }
  }
  return {enumerated:graphs.length,retained:rows.length,elevenEdgeTrees:trees.length,rows};
}
module.exports = {contactPairs,run};
if (require.main === module) console.log(JSON.stringify(run()));
