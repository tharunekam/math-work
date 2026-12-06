/** Exhaust the completions of a sixteen-cycle with no four- or eight-cycle. */
function ringSearchTools(capacity) {
  const bit = vertex => 1 << vertex;
  const lowest = bits => 31 - Math.clz32(bits & -bits);
  function population(bits) {
    let pairs = bits - ((bits >>> 1) & 0x55555555);
    let quads = (pairs & 0x33333333) + ((pairs >>> 2) & 0x33333333);
    return (((quads + (quads >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
  }
  const neighbors = Array(capacity).fill(0);
  function toggle(left, right) {
    neighbors[left] ^= bit(right);
    neighbors[right] ^= bit(left);
  }
  for (let vertex = 0; vertex < 16; vertex++) toggle(vertex, (vertex + 1) % 16);
  function legal(root, candidates) {
    let forbidden = 0;
    function walk(tip, seen, depth) {
      let next = neighbors[tip] & ~seen;
      if (depth === 2 || depth === 6) forbidden |= next & candidates;
      if (depth === 6) return;
      while (next && (candidates & ~forbidden)) {
        const vertex = lowest(next);
        walk(vertex, seen | bit(vertex), depth + 1);
        next &= next - 1;
      }
    }
    walk(root, bit(root), 0);
    return candidates & ~forbidden;
  }
  return {bit, lowest, population, neighbors, toggle, legal};
}

function fixedMarks(order, marks) {
  const {bit, lowest, population, neighbors, toggle, legal} = ringSearchTools(order);
  const quotas = neighbors.map((_, vertex) => marks.includes(vertex) ? 2 : 3);
  let states = 0;
  let shortages = 0;
  let witness = null;
  function fill(pivot, candidates, count) {
    if (witness || population(candidates) < count) return;
    if (count === 0) {
      visit();
      return;
    }
    while (candidates && !witness) {
      const next = lowest(candidates);
      candidates &= candidates - 1;
      if (population(candidates) + 1 < count) break;
      toggle(pivot, next);
      const remaining = count === 1 ? candidates : legal(pivot, candidates);
      fill(pivot, remaining, count - 1);
      toggle(pivot, next);
    }
  }
  function visit() {
    states++;
    let best = Infinity;
    let pivot = -1;
    let options = 0;
    let required = 0;
    for (let vertex = 0; vertex < order; vertex++) {
      const deficit = quotas[vertex] - population(neighbors[vertex]);
      if (deficit <= 0) continue;
      const candidates = legal(vertex, (bit(order)-1) & ~(neighbors[vertex] | bit(vertex)));
      const slack = population(candidates) - deficit;
      if (slack < 0) {
        shortages++;
        return;
      }
      if (slack < best) {
        best = slack;
        pivot = vertex;
        options = candidates;
        required = deficit;
      }
    }
    if (pivot < 0) witness = neighbors.slice();
    else fill(pivot, options, required);
  }
  visit();
  return {order, marks, states, shortages, witness};
}

function flexibleMarks(capacity) {
  const {bit, lowest, population, neighbors, toggle, legal} = ringSearchTools(capacity);
  let states = 0;
  let shortages = 0;
  let witness = null;
  function fill(order, closed, pivot, existing, needed) {
    if (witness) return;
    if (needed <= 0) {
      visit(order, closed);
      return;
    }
    if (population(existing) + capacity - order < needed) return;
    if (!existing) {
      for (let offset = 0; offset < needed; offset++) toggle(pivot, order + offset);
      visit(order + needed, closed);
      for (let offset = 0; offset < needed; offset++) toggle(pivot, order + offset);
      return;
    }
    const next = lowest(existing);
    const rest = existing & ~bit(next);
    fill(order, closed, pivot, rest, needed);
    toggle(pivot, next);
    fill(order, closed, pivot, needed === 1 ? rest : legal(pivot, rest), needed - 1);
    toggle(pivot, next);
  }
  function visit(order, closed) {
    states++;
    let best = Infinity;
    let pivot = -1;
    let options = 0;
    const mayClose = population(closed) < 2;
    for (let vertex = 0; vertex < order; vertex++) {
      const degree = population(neighbors[vertex]);
      if ((closed & bit(vertex)) || degree >= 3) continue;
      const candidates = legal(vertex, (bit(order)-1) & ~(neighbors[vertex] | bit(vertex) | closed));
      const slack = population(candidates) + capacity - order - (3 - degree);
      if (slack < (mayClose ? -1 : 0)) {
        shortages++;
        return;
      }
      if (slack < best) {
        best = slack;
        pivot = vertex;
        options = candidates;
      }
    }
    if (pivot < 0) {
      witness = {order, closed, neighbors:neighbors.slice(0,order)};
      return;
    }
    const degree = population(neighbors[pivot]);
    if (mayClose) fill(order, closed | bit(pivot), pivot, options, 2 - degree);
    fill(order, closed, pivot, options, 3 - degree);
  }
  visit(16, 0);
  return {capacity, states, shortages, witness};
}

const exact = [];
for (let order = 16; order <= 18; order++) {
  const representatives = Array.from({length:8}, (_,i) => [0,i+1]);
  if (order >= 17) representatives.push([0,16]);
  if (order >= 18) representatives.push([16,17]);
  for (const marks of representatives) exact.push(fixedMarks(order, marks));
}
const flexible = flexibleMarks(18);
const totals = [16,17,18].map(order => exact.filter(r => r.order === order).reduce((s,r) => s+r.states,0));
if (exact.some(r => r.witness) || flexible.witness || totals.join(",") !== "2738,23809,281061" ||
    flexible.states !== 536859 || flexible.shortages !== 199331) {
  throw Error("reproduction differs from the exhaustive finite census");
}
process.stdout.write(JSON.stringify({exact_orders:exact, totals, flexible}, null, 2) + "\n");
