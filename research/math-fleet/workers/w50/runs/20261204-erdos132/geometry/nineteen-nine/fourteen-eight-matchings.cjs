'use strict';
const {setup: matchingSearch} = require('./sixteen-eight-matchings.cjs');
const {prepare} = require('./fifteen-eight-side-grade.cjs');
const {paletteWitnesses} = require('./palette-witnesses.cjs');
const {convexLengthCones} = require('./convex-length-cones.cjs');
const localTemplates = require('./small-rank-catalogues.cjs');
const {secondDistanceWedges} = require('./second-distance-wedges.cjs');
const {feasible} = require('./strict-gap-cone.cjs');
const {angleTest} = require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const grams = require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');

// A cyclic labelling of the endpoints may be changed by any dihedral symmetry
// preserving the marked diameter graph. Keep a lexicographically least word.
function canonicalDomains(n, edges) {
  const pairs = [], id = Array.from({length:n}, () => Array(n).fill(-1));
  for (let a=0; a<n; a++) for (let b=a+1; b<n; b++) {
    id[a][b] = id[b][a] = pairs.length;
    pairs.push([a,b]);
  }
  const diameter = new Set(edges.map(([a,b]) => id[a][b]));
  const symmetries = [];
  for (let offset=0; offset<n; offset++) for (const sign of [1,-1]) {
    const perm = a => (offset+sign*a+n)%n;
    const indices = pairs.map(([a,b]) => id[perm(a)][perm(b)]);
    if ([...diameter].every(e => diameter.has(indices[e])) && indices.some((e,i) => e!==i)) {
      symmetries.push(indices);
    }
  }
  return domains => {
    let changed = false;
    for (const indices of symmetries) {
      for (let i=0; i<indices.length; i++) {
        const j=indices[i];
        if (i===j) continue;
        const left=domains[i], right=domains[j];
        if (left===right && !(left & (left-1))) continue;
        const first = left & -left, last = 1 << (31-Math.clz32(right));
        const newLeft=left & ((last<<1)-1), newRight=right & ~(first-1);
        if (!newLeft || !newRight) return {ok:false,rule:'noncanonical-dihedral-word'};
        domains[i]=newLeft;
        domains[j]=newRight;
        if (left!==newLeft || right!==newRight) changed=true;
        if (newLeft!==newRight || (newLeft & (newLeft-1))) break;
      }
    }
    return {ok:true,changed};
  };
}

function setup(templates = require('./small-rank-catalogues.json')) {
  const small = localTemplates.prepare(10,templates,48,24);
  const cones = convexLengthCones(10,8,true);
  const principal = grams.testPrincipal(() => false);
  const angles = angleTest(10,7,true,feasible);
  const gramCache = new Map();
  const allEight = paletteWitnesses(10,8,[[10,8]]);
  function prepareFourteen(n,edges,quartets) {
    const base = prepare(n,edges,quartets);
    const canonical = canonicalDomains(n,edges);
    const secondDistance = secondDistanceWedges(n,edges,8);
    return args => {
      let seed = args.seed;
      for (;;) {
        const result = base({...args,seed});
        if (!result.ok) return result;
        const palette = allEight(result.domains);
        if (!palette.ok) return palette;
        const symmetry = canonical(result.domains);
        if (!symmetry.ok) return symmetry;
        const wedge = secondDistance(result.domains);
        if (!wedge.ok) return wedge;
        const local = small.test(result.domains);
        if (!local.ok) return local;
        if (palette.changed || symmetry.changed || local.changed || wedge.changed) {
          seed = result.domains;
          continue;
        }
        const fixed = result.domains.reduce((count,mask) => count+(!(mask & (mask-1)) ? 1 : 0),0);
        if (fixed >= 20) {
          const obstruction=principal(n,result.domains,gramCache,grams.gram);
          if (obstruction) return {ok:false,rule:obstruction};
        }
        if (fixed >= 23) {
          const angleObstruction=angles(result.domains,result.circles);
          if (angleObstruction) return {ok:false,rule:angleObstruction};
        }
        const cone = cones.run(result.domains);
        return cone.ok ? result : cone;
      }
    };
  }
  const search = matchingSearch(prepareFourteen);
  function graph(i) {
    const original = search.graph(i);
    function advance(previous,budget) {
      if (previous && !['fourteen-eight-cones-v1','fourteen-eight-cones-v2','fourteen-eight-cones-v3','fourteen-eight-cones-v4','fourteen-eight-cones-v5'].includes(previous.grade)) throw Error('unexpected endpoint grade');
      const next = original.advance(previous,budget);
      next.grade = 'fourteen-eight-cones-v5';
      return next;
    }
    return {advance};
  }
  return {graph,indices:search.indices};
}
module.exports = {setup,canonicalDomains};
if (require.main === module) {
  const fs = require('node:fs');
  const [index,budget,file] = process.argv.slice(2);
  const previous = fs.existsSync(file) ? JSON.parse(fs.readFileSync(file,'utf8')) : null;
  const state = setup().graph(Number(index)).advance(previous,Number(budget));
  fs.writeFileSync(file+'.tmp',JSON.stringify(state)+'\n');
  fs.renameSync(file+'.tmp',file);
  console.log(JSON.stringify({index:state.i,nodes:state.nodes,remaining:state.stack.length,words:state.words.length,leaves:state.leaves}));
}
