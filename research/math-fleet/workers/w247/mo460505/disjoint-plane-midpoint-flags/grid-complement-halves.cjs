'use strict';
const assert = require('node:assert/strict');
const {models, range, choose} = require('./pasch-cone-fillings.cjs');
const count = a => a ? 1 + count(a & (a - 1)) : 0;
const histogram = xs => xs.reduce((h, x) => (h[x] = (h[x] || 0) + 1, h), {});
const pts = range(13);
function regularHalves(lines) {
  const degree = new Uint8Array(13);
  const suffix = range(27).map(() => new Uint8Array(13));
  for (let i = 25; i >= 0; i--) {
    suffix[i].set(suffix[i + 1]);
    for (const p of lines[i]) suffix[i][p]++;
  }
  const halves = [];
  function visit(i, mask, n) {
    if (n > 13 || n + 26 - i < 13) return;
    for (const p of pts)
      if (degree[p] > 3 || degree[p] + suffix[i][p] < 3) return;
    if (i === 26) { halves.push(mask); return; }
    visit(i + 1, mask, n);
    for (const p of lines[i]) degree[p]++;
    visit(i + 1, mask | (1 << i), n + 1);
    for (const p of lines[i]) degree[p]--;
  }
  visit(0, 0, 0);
  return halves;
}
function allGrids(lines) {
  const byUnion = new Map();
  for (const triple of choose(range(26), 3)) {
    const union = [...new Set(triple.flatMap(id => lines[id]))].sort((a,b) => a-b);
    if (union.length !== 9) continue;
    const key = union.join(',');
    if (!byUnion.has(key)) byUnion.set(key, []);
    byUnion.get(key).push(triple);
  }
  const out = [];
  for (const [key, partitions] of byUnion) for (const [a,b] of choose(partitions, 2)) {
    if (a.some(i => b.includes(i))) continue;
    assert.ok(a.every(i => b.every(j => lines[i].some(x => lines[j].includes(x)))));
    const occupied = key.split(',').map(Number);
    out.push({mask: [...a,...b].reduce((k,i) => k | (1 << i), 0),
      complement: pts.filter(p => !occupied.includes(p))});
  }
  return out;
}
function audit(m) {
  const halves = regularHalves(m.lines), grids = allGrids(m.lines);
  const centers = halves.filter(s => halves.filter(t => count(s ^ t) === 6).length === 13);
  assert.equal(halves.length, 28); assert.equal(centers.length, 2);
  assert.equal(centers[0] ^ centers[1], (1 << 26) - 1);
  const high = m.lines.reduce((mask, l, i) => {
    const u = m.lines.filter(other => {
      if (l.some(p => other.includes(p))) return false;
      const mult = Object.values(histogram(l.flatMap(a => other.map(b => m.op[a][b]))));
      return mult.includes(3) || mult.filter(x => x === 2).length === 3;
    }).length;
    return mask | (u >= 7 ? (1 << i) : 0);
  }, 0);
  const closest = centers.slice().sort((a,b) => count(a ^ high) - count(b ^ high));
  assert.ok(count(closest[0] ^ high) < count(closest[1] ^ high));
  const preferred = closest[0], switches = halves.map(t => t ^ preferred).filter(s => count(s) === 6);
  assert.deepEqual(switches.slice().sort((a,b)=>a-b), grids.map(g => g.mask).slice().sort((a,b)=>a-b));
  const blocks = grids.map(g => g.complement);
  assert.equal(new Set(blocks.map(b => b.join(','))).size, 13);
  const pairDegrees = choose(pts,2).map(([p,q]) => blocks.filter(z => z.includes(p) && z.includes(q)).length);
  const blockInfo = blocks.map(b => {
    const tris = choose(b,3), edges = choose(b,2).map(([p,q]) => m.op[p][q]);
    return {physicalLines: tris.filter(([p,q,r]) => m.op[p][q]===r).length,
      strong: tris.filter(([p,q,r]) => m.op[p][q]!==r && m.op[m.op[p][q]][m.op[p][r]]===m.op[q][r]).length,
      distinctMidpoints: new Set(edges).size};
  });
  assert.ok(pts.every(p => blocks.filter(b => b.includes(p)).length === 4));
  const star = [];
  if (pairDegrees.every(d => d === 1)) {
    for (const p of pts) {
      const pencil = blocks.filter(b => b.includes(p));
      const pairs = m.lines.map((l,j) => [l,j]).filter(([l]) => l.includes(p)).map(([l,j]) =>
        [l.filter(x => x!==p).map(x => pencil.findIndex(b => b.includes(x))).sort(), Boolean((preferred >> j)&1)]);
      assert.equal(new Set(pairs.map(([e]) => e.join(','))).size,6);
      assert.ok(pairs.every(([e]) => e[0]!==e[1]));
      const central = range(4).filter(q => pairs.filter(([,selected])=>selected).every(([e])=>e.includes(q)));
      assert.equal(central.length,1);
      const special=pencil[central[0]];
      const others=special.filter(q=>q!==p),[a,b,c]=others;
      const strong=m.op[m.op[a][b]][m.op[a][c]]===m.op[b][c];
      star.push({p,special,oppositeStrong:strong});
    }
    assert.equal(new Set(star.map(k=>k.special.join(','))).size,13);
  }
  return {halves:halves.length,regularHalfDistancesFromPreferred:histogram(halves.map(v=>count(v^preferred))),
    distanceFromHalfToHigh:closest.map(v=>count(v^high)),grids:blocks.length,gridComplements:blocks,
    pairDegrees:histogram(pairDegrees),containingPhysicalLine: blockInfo.filter(s=>s.physicalLines).length,
    strongTripleCount:histogram(blockInfo.map(s=>s.strong)),numberOfDistinctMidpoints:histogram(blockInfo.map(s=>s.distinctMidpoints)),
    oppositeStrongAtStar:histogram(star.map(s=>s.oppositeStrong))};
}
const results = models.map(audit);
assert.deepEqual(results.map(r=>r.pairDegrees),[{1:78},{0:15,1:48,2:15}]);
assert.deepEqual(results.map(r=>r.containingPhysicalLine),[0,4]);
console.log(JSON.stringify(results,null,2));
