import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const finiteOffsets = [[],[0],[0,1],[0,1,2],[0,1],[0,1],[0,1,4],[0,1,2],[0,1,4],[0,1,3],[0,1,3],[0,2,5],[0,4,6,7],[0,1,3,9],[0,1,4,10],[0,1,3,8],[0,1,4,10],[0,1,5,16],[0,1,4,10],[0,1,4,10],[0,1,4,10],[0,1,3,8,12],[0,1,3,8,12],[0,1,3,8,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12,17],[0,1,4,10,12,17],[0,1,4,10,12,17],[0,1,4,10,12,17]];
const offsets = [0, 1, 4, 10, 12, 17];
const triangle = n => n * (n - 1) / 2;

// At most nine vertices are selected. Translation puts one vertex of the
// smaller nonempty side at zero. Choose the largest attainable column degrees.
function largestOnNine(order, shifts) {
  let largest = 0;
  for (let size = 1; size <= Math.min(4, order); size++) {
    const degrees = new Uint8Array(order);
    function update(row, delta) {
      for (const shift of shifts) degrees[(row + shift) % order] += delta;
    }
    function choose(start, left) {
      if (left === 0) {
        const columns = Array.from(degrees).sort((a, b) => b - a);
        const edges = columns.slice(0, 9 - size).reduce((a, b) => a + b, 0);
        largest = Math.max(largest, edges);
        return;
      }
      for (let row = start; row <= order - left; row++) {
        update(row, 1);
        choose(row + 1, left - 1);
        update(row, -1);
      }
    }
    update(0, 1);
    choose(1, size - 1);
  }
  return largest;
}

function exceptionalPairs() {
  const differences = new Set(offsets.flatMap(a => offsets.filter(b => a !== b).map(b => a - b)));
  assert.equal(differences.size, 30);
  assert.ok([...differences].every(difference => Math.abs(difference) <= 17));
  for (let order = 1; order <= 34; order++) {
    const shifts = finiteOffsets[order];
    assert.equal(new Set(shifts).size, shifts.length);
    assert.ok(shifts.every(offset => Number.isInteger(offset) && offset >= 0 && offset < order));
    if (order >= 31) assert.equal(shifts.length, 6);
    assert.ok(largestOnNine(order, shifts) <= 11);
  }
  const attained = new Set();
  for (let n = 0; n <= 159; n++) {
    const order = Math.floor(n / 4);
    const degree = (finiteOffsets[order] ?? offsets).length;
    for (let edges = 0; edges <= order * degree; edges++) {
      attained.add(triangle(n) - 2 * edges);
    }
  }
  const required = new Set();
  for (let internal = 130; internal <= triangle(123); internal++) {
    if (attained.has(internal)) continue;
    required.add([130, internal + 1].join(","));
    required.add([131, internal + 2].join(","));
  }
  assert.equal(required.size, 2610);
  return required;
}

// Paint all literal finite edges and all attachments to the infinite tail.
function verifyGraph(target, total, a, b, d, encoded) {
  const n = a + b + d;
  assert.ok(n > 0 && n <= 2 * total && encoded >= 0 && encoded < 3 ** 9);
  const modes = Array.from({ length: 9 }, (_, role) => Math.floor(encoded / 3 ** role) % 3);
  const roleColors = new Uint32Array(9);
  let nextColor = 1;
  function paint(role) {
    if (modes[role] === 0) return 0;
    if (modes[role] === 2) return nextColor++;
    if (roleColors[role] === 0) roleColors[role] = nextColor++;
    return roleColors[role];
  }
  const groupOf = i => i < a ? 0 : i < a + b ? 1 : 2;
  const crossRoles = [[0, 6, 7], [6, 0, 8], [7, 8, 0]];
  const edges = new Uint32Array(n * n);
  const spokes = new Uint32Array(n);
  for (let j = 0; j < n; j++) {
    const right = groupOf(j);
    spokes[j] = paint(2 * right + 1);
    for (let i = 0; i < j; i++) {
      const left = groupOf(i);
      const role = left === right ? 2 * left : crossRoles[left][right];
      edges[j * n + i] = paint(role);
    }
  }
  assert.equal(nextColor, total);

  function include(vertex, x, y, z, seen, added) {
    let increase = 0;
    function use(color) {
      if (seen[color]) return;
      seen[color] = 1;
      increase++;
      if (added) added.push(color);
    }
    use(spokes[vertex]);
    const row = vertex * n;
    for (let i = 0; i < x; i++) use(edges[row + i]);
    for (let i = a; i < a + y; i++) use(edges[row + i]);
    for (let i = a + b; i < a + b + z; i++) use(edges[row + i]);
    return increase;
  }

  const base = new Uint8Array(total);
  base[0] = 1;
  let baseCount = 1;
  let patterns = 0;
  for (let x = 0; x <= a; x++) {
    const seen = base.slice();
    let count = baseCount;
    for (let y = 0; y <= b; y++) {
      let current = count;
      const added = [];
      for (let z = 0; z <= d; z++) {
        patterns++;
        assert.notEqual(current, target);
        if (z < d) current += include(a + b + z, x, y, z, seen, added);
        else if (x === a && y === b) assert.equal(current, total);
      }
      for (const color of added) seen[color] = 0;
      if (y < b) count += include(a + y, x, y, 0, seen);
    }
    if (x < a) baseCount += include(x, x, 0, 0, base);
  }
  return { patterns, edges: triangle(n), order: n };
}

const required = exceptionalPairs();
const data = readFileSync(new URL("./bounded-nine-witnesses.csv", import.meta.url), "utf8").trimEnd().split("\n");
assert.equal(data.shift(), "target,total,a,b,d,modes_base3");
const totals = { graphs: 0, edges: 0, patterns: 0, maxOrder: 0 };
for (const line of data) {
  const row = line.split(",").map(Number);
  assert.equal(row.length, 6);
  assert.ok(row.every(value => Number.isSafeInteger(value) && value >= 0));
  const [target, total] = row;
  assert.ok(required.delete([target, total].join(",")), "unexpected or duplicate certificate");
  const check = verifyGraph(...row);
  totals.graphs++;
  totals.edges += check.edges;
  totals.patterns += check.patterns;
  totals.maxOrder = Math.max(totals.maxOrder, check.order);
}
assert.equal(required.size, 0);
assert.deepEqual(totals, { graphs: 2610, edges: 11427481, patterns: 4054743, maxOrder: 176 });
console.log(JSON.stringify(totals));
