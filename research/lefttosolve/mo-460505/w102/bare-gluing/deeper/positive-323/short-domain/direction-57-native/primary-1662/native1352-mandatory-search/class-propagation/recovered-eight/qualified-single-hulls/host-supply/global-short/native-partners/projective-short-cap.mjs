// Projective directions of F_3^7 use their smaller nonzero ternary encoding x or -x.
// Each supplied forbidden pair must be proved in the same mathematical branch as the input.
const order = 2187;
const opposite = new Uint16Array(order);
const canonical = new Uint16Array(order);
const directions = [];
function add(a, b) {
  let result = 0;
  for (let place = 1; place < order; place *= 3) {
    result += (((Math.floor(a / place) % 3) + (Math.floor(b / place) % 3)) % 3) * place;
  }
  return result;
}
for (let x = 1; x < order; x++) {
  opposite[x] = add(x, x);
  canonical[x] = Math.min(x, opposite[x]);
  if (canonical[x] === x) directions.push(x);
}
function isDirection(x) { return Number.isInteger(x) && x > 0 && x < order && canonical[x] === x; }
function checkDirections(values) {
  const result = new Set(values);
  for (const x of result) if (!isDirection(x)) throw new Error('Invalid canonical projective direction ' + x);
  return result;
}
function randomSource(seed) {
  let state = seed || 1;
  return () => {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return state >>> 0;
  };
}
// A singleton passing the domain test can still be incompatible with other singletons.
export function createShortCapBounder(forbiddenShortPairs = []) {
  const external = Array.from({length: order}, () => new Set());
  for (const [a, b] of forbiddenShortPairs) {
    if (!isDirection(a) || !isDirection(b) || a === b) throw new Error('Invalid short-pair certificate');
    external[a].add(b);
    external[b].add(a);
  }
  const secants = new Map();
  function line(a, b) {
    const key = order * Math.min(a, b) + Math.max(a, b);
    if (!secants.has(key)) secants.set(key, [canonical[add(a, b)], canonical[add(a, opposite[b])]]);
    return secants.get(key);
  }
  return function bound({required, possible = directions, passes = 4, stopBelow = 0, seed = 323}) {
    if (!Number.isInteger(passes) || passes < 1) throw new Error('passes must be a positive integer');
    const fixed = checkDirections(required);
    const domain = checkDirections(possible);
    const mandatory = [...fixed].sort((a,b) => a-b);
    const contradiction = explanation => ({consistent:false, upper:null, contradiction:explanation, required:mandatory});
    const forbidden = new Map();
    for (const a of mandatory) {
      if (!domain.has(a)) return contradiction(['outside_supplied_domain',a]);
      for (const b of external[a]) {
        if (fixed.has(b)) return contradiction(['forbidden_pair',a,b]);
        if (domain.has(b)) forbidden.set(b,['forbidden_pair',a,b]);
      }
    }
    for (let i = 0; i < mandatory.length; i++) {
      const a = mandatory[i];
      for (let j = 0; j < i; j++) {
        const b = mandatory[j];
        for (const z of line(a,b)) {
          if (fixed.has(z)) return contradiction(['three_collinear',a,b,z]);
          if (domain.has(z)) forbidden.set(z,['secant_of_required',a,b]);
        }
      }
    }
    const optional = [...domain].filter(x => !fixed.has(x) && !forbidden.has(x)).sort((a,b) => a-b);
    const optionalSet = new Set(optional);
    const neighbors = new Map(optional.map(x => [x,new Set()]));
    for (const x of optional) {
      const row = neighbors.get(x);
      for (const y of external[x]) if (optionalSet.has(y)) row.add(y);
      for (const s of mandatory) for (const y of line(x,s)) if (optionalSet.has(y)) row.add(y);
    }
    function partition(ordered) {
      const classes = [];
      for (const x of ordered) {
        let best = -1;
        const edges = neighbors.get(x);
        for (let j = 0; j < classes.length; j++) {
          if (classes[j].every(y => edges.has(y))) { best = j; break; }
        }
        if (best < 0) classes.push([x]); else classes[best].push(x);
      }
      return classes;
    }
    // The first deterministic pass is increasing physical direction. Further orders can only improve the bound.
    let best = partition(optional);
    const random = randomSource(seed);
    for (let run = 1; run < passes && fixed.size + best.length >= stopBelow; run++) {
      const score = new Map(optional.map(x => [x, neighbors.get(x).size * (run === 1 ? 65536 : 1) + (random() % 32)]));
      const ordered = [...optional].sort((x,y) => score.get(y)-score.get(x) || x-y);
      const trial = partition(ordered);
      if (trial.length < best.length) best = trial;
    }
    return {consistent:true, required:mandatory, optional, exclusions:[...forbidden].sort((a,b)=>a[0]-b[0]),
      cliques:best, individualUpper:fixed.size+optional.length, upper:fixed.size+best.length};
  };
}

// Verify a supplied clique cover by direct projective addition, with no dependence on a greedy ordering.
export function verifyShortCapCover(input, physicalPairs, result) {
  const fixed = checkDirections(input.required);
  const possible = checkDirections(input.possible === undefined ? directions : input.possible);
  const pairs = new Set(physicalPairs.map(([x,y]) => order*Math.min(x,y)+Math.max(x,y)));
  const prohibited = (x,y) => pairs.has(order*Math.min(x,y)+Math.max(x,y));
  const insideLine = (a,b,z) => canonical[add(a,b)] === z || canonical[add(a,opposite[b])] === z;
  if (!result.consistent) {
    const [kind,a,b,z] = result.contradiction;
    if (!fixed.has(a)) throw new Error('Unproved forced direction');
    if (kind === 'outside_supplied_domain' && !possible.has(a)) return true;
    if (!fixed.has(b)) throw new Error('Unproved second direction');
    if (kind === 'forbidden_pair' && prohibited(a,b)) return true;
    if (kind === 'three_collinear' && a !== b && a !== z && b !== z && fixed.has(z) && insideLine(a,b,z)) return true;
    throw new Error('Incorrect contradiction');
  }
  if (fixed.size !== result.required.length || !result.required.every(x => fixed.has(x)) || ![...fixed].every(x => possible.has(x))) throw new Error('Required set mismatch');
  const available = new Set([...possible].filter(x => !fixed.has(x)));
  for (const [x,reason] of result.exclusions) {
    if (!available.delete(x)) throw new Error('Repeated or incorrectly excluded direction');
    const [kind,a,b] = reason;
    if (kind === 'forbidden_pair' && fixed.has(a) && x === b && prohibited(a,x)) continue;
    if (kind === 'secant_of_required' && a !== b && fixed.has(a) && fixed.has(b) && insideLine(a,b,x)) continue;
    throw new Error('Unproved unary exclusion');
  }
  if (result.optional.length !== available.size || !result.optional.every(x => available.has(x))) throw new Error('Optional set mismatch');
  for (const group of result.cliques) {
    if (!group.length) throw new Error('Empty clique');
    for (let i=0;i<group.length;i++) {
      const x=group[i]; if (!available.delete(x)) throw new Error('Invalid clique partition');
      for (let j=0;j<i;j++) {
        const y=group[j];
        if (!prohibited(x,y) && !fixed.has(canonical[add(x,y)]) && !fixed.has(canonical[add(x,opposite[y])])) throw new Error('Unproved clique edge');
      }
    }
  }
  if (available.size || result.upper !== fixed.size+result.cliques.length || result.individualUpper !== fixed.size+result.optional.length) throw new Error('Incorrect cardinal bound');
  return true;
}
