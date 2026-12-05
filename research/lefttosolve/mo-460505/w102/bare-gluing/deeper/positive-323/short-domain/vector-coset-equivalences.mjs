// Point membership in a nonvector plane is equivalent to a signed local
// table cell when a candidate vector-plane coset already shares a known pair.
export function indexFragmentPairs(geometry, certifiedFragments) {
  const {n, add, sub, rep} = geometry;
  const pairs = Array.from({length: n}, () => []);
  for (const [fragment, entry] of certifiedFragments.entries()) {
    const points = entry[1];
    for (let i = 1; i < points.length; i++) {
      for (let j = 0; j < i; j++) {
        const x = points[i], y = points[j];
        pairs[rep[sub(x, y)]].push([fragment, x, y, add(x, y)]);
      }
    }
  }
  return pairs;
}

// Return a predicate on 13-entry local templates in the convention of
// allTemplateTables().balanced. A physical table can instead be checked with
// acceptsPhysical(), which expects an iterable of [representative, signed sum].
export function vectorCosetFilter(geometry, basis, indexedPairs, canonicalGroups) {
  const {n, add, sub, neg, rep, localDirs} = geometry;
  if (basis.length !== 3 || canonicalGroups.length !== 3481*n) {
    throw Error('Expected a three-vector basis and 3481 incidence rows.');
  }
  const points = new Int16Array(27), local = new Int16Array(n).fill(-1);
  for (let t = 0; t < 27; t++) {
    let value = 0, q = t;
    for (const v of basis) {
      const digit = q%3;
      q = Math.floor(q/3);
      if (digit) value = add(value, digit === 1 ? v : neg[v]);
    }
    if (local[value] >= 0) throw Error('The three supplied vectors are dependent.');
    points[t] = value;
    local[value] = t;
  }
  const axes = localDirs.map(t => rep[points[t]]);
  const nodeCount = 13*27;
  const parent = Uint16Array.from({length: nodeCount}, (_,i) => i);
  function root(i) {
    while (parent[i] !== i) {parent[i] = parent[parent[i]]; i = parent[i];}
    return i;
  }
  const incidenceCell = new Map();
  for (let a = 0; a < axes.length; a++) {
    for (const [fragment, x, y, sum] of indexedPairs[axes[a]]) {
      for (let t = 0; t < 27; t++) {
        const z = sub(points[t], sum);
        if (z === x || z === y) continue;
        const group = canonicalGroups[fragment*n + z], cell = 27*a+t;
        const old = incidenceCell.get(group);
        if (old === undefined) {
          incidenceCell.set(group, cell);
        } else {
          const i = root(cell), j = root(old);
          parent[Math.max(i,j)] = Math.min(i,j);
        }
      }
    }
  }
  const classes = Array.from({length: nodeCount}, () => []);
  for (let i = 0; i < nodeCount; i++) classes[root(i)].push(i);
  const relations = classes.filter(c => c.length > 1);
  const checks = new Array(nodeCount);
  for (const eq of relations) for (const cell of eq) checks[cell] = eq;
  function accepts(localTable) {
    if (localTable.length !== 13) throw Error('Expected thirteen local signed totals.');
    for (let a = 0; a < 13; a++) {
      const value = localTable[a];
      if (!Number.isInteger(value) || value < 0 || value >= 27) throw Error('Total outside local coordinates.');
      const related = checks[27*a+value];
      if (!related) continue;
      for (const other of related) {
        if (localTable[Math.floor(other/27)] !== other%27) return false;
      }
    }
    return true;
  }
  function acceptsPhysical(signedPairs) {
    const physical = new Map(signedPairs);
    if (physical.size !== 13 || axes.some(a => !physical.has(a))) throw Error('Physical axes do not match this basis.');
    return accepts(axes.map(a => local[physical.get(a)]));
  }
  return {axes, points, relations, accepts, acceptsPhysical};
}
