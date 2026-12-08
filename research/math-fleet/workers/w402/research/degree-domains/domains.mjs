// Compute upper bounds on the neighbors of each placed graph vertex. Known
// edges are never removed. The extra vertex in the cut test represents every
// unplaced vertex; contraction can add paths and so preserves this upper bound.
const bit = vertex => 1 << vertex;
const first = mask => 31 - Math.clz32(mask & -mask);
function population(mask) {
  let count = 0;
  for (; mask; mask &= mask-1) count++;
  return count;
}
function* labels(mask) {
  for (; mask; mask &= mask-1) yield first(mask);
}

function avoidLengths(rows, start, candidates, depths) {
  let possible = candidates;
  function visit(depth, here, seen) {
    if (!possible) return;
    let choices = rows[here] & ~seen;
    if (depth === 1) {
      possible &= ~choices;
      return;
    }
    for (const neighbor of labels(choices)) {
      visit(depth-1, neighbor, seen | bit(neighbor));
      if (!possible) return;
    }
  }
  for (const depth of depths) {
    if (depth < rows.length && possible) visit(depth, start, bit(start));
  }
  return possible;
}

function upperRows(order, rows, marked, paths, capacity, depths, includeEndChord) {
  const size = rows.length;
  const all = bit(size)-1;
  const path = bit(order)-1;
  let high = 0, sealed = 0, ends = bit(0) | bit(order-1);
  for (const p of paths) ends |= bit(p[0]) | bit(p.at(-1));
  // Rotation of the planted Hamilton path supplies additional tested endpoints.
  for (let i = 1; i < order - Number(!includeEndChord); i++) {
    if (rows[0] & bit(i)) ends |= bit(i-1);
  }
  for (let i = Number(!includeEndChord); i+1 < order; i++) {
    if (rows[order-1] & bit(i)) ends |= bit(i+1);
  }
  for (let i = 0; i < size; i++) {
    if (population(rows[i]) >= 4) high |= bit(i);
  }
  for (let i = 0; i < size; i++) {
    const degree = population(rows[i]);
    if ((marked & bit(i)) && degree === 2) sealed |= bit(i);
    if (degree >= 3 && (rows[i] & (marked | high))) sealed |= bit(i);
  }
  const inside = rows.slice(), room = [];
  for (let i = 0; i < size; i++) {
    const current = bit(i);
    room.push((sealed & current) || (ends & current) ? 0 : capacity - size);
    if (sealed & current) continue;
    let possible = all & ~(sealed | rows[i] | (bit(i+1)-1));
    if (ends & current) possible &= path;
    if (i >= order) possible &= ~ends;
    possible = avoidLengths(rows, i, possible, depths);
    inside[i] |= possible;
    for (const j of labels(possible)) inside[j] |= current;
  }
  return {inside, room, high};
}

export function assessPotential(order, rows, marked, paths) {
  const size = rows.length, all = bit(size)-1, exterior = size<21 ? bit(size) : 0;
  const {inside, room, high} = upperRows(order, rows, marked, paths, 21, [3,7,15], false);
  const upper = inside.slice();
  if (exterior) upper.push(0);
  let forced = marked, tooSmall = false;
  for (let i = 0; i < size; i++) {
    if (room[i]) {
      upper[i] |= exterior;
      upper[size] |= bit(i);
    } else {
      const degree = population(inside[i]);
      if (degree<2) tooSmall = true;
      if (degree<=2) forced |= bit(i);
    }
  }
  const low = population(forced)>2;
  const clash = [...labels(forced)].some(i => rows[i] & (forced | high));
  let cut = 0;
  for (let v = 0; v < size; v++) {
    const allowed = (all|exterior) & ~bit(v);
    const named = allowed & all;
    let front = named & -named, seen = front;
    while (front) {
      let next = 0;
      for (const u of labels(front)) next |= upper[u];
      front = next & allowed & ~seen;
      seen |= front;
    }
    if ((seen & named) !== named) { cut = bit(v); break; }
  }
  return {tooSmall, low, clash, cut, core: Boolean(tooSmall||low||clash||cut), forced};
}

export function cascade(order, original, initialMarks, paths, options = {}) {
  const rows = original.slice(), size = rows.length;
  const capacity = options.capacity ?? 21, depths = options.depths ?? [3,7,15];
  let marked = initialMarks, rounds = 0, inserted = 0, implied = 0;
  const result = why => ({closed: why !== 'stable', why, rounds, inserted, implied});
  // Every changing round discovers an edge or marks a previously unmarked
  // vertex. The strict bound covers all 210 edges and 21 vertices.
  while (++rounds < 245) {
    if (population(marked)>2) return result('three low vertices');
    const {inside, room, high} = upperRows(order, rows, marked, paths, capacity, depths, true);
    for (let i = 0; i < size; i++) {
      if ((marked & bit(i)) && (population(rows[i])>2 || (rows[i] & (marked | high)))) {
        return result('low vertex constraint');
      }
      if ((high & bit(i)) && (rows[i] & high)) return result('adjacent high vertices');
    }
    const maxDegree = inside.map((row,i) => population(row)+room[i]);
    if (maxDegree.some(d => d<2)) return result('degree below two');
    const newLow = maxDegree.reduce((mask,d,i) => d===2 ? mask|bit(i) : mask, marked);
    if (newLow !== marked) {
      options.onLow?.(newLow & ~marked);
      implied += population(newLow & ~marked);
      marked = newLow;
      continue;
    }
    let changed = false;
    for (let i = 0; i < size; i++) {
      const cannotBeLow = population(marked)===2 || (rows[i] & (marked|high))
        || population(rows[i])>=3;
      const quota = (marked & bit(i)) || !cannotBeLow ? 2 : 3;
      if (maxDegree[i]<quota) return result('degree below quota');
      if (maxDegree[i]!==quota) continue;
      // All current options are necessary when their total equals the quota.
      // Recheck each forced edge against edges forced earlier in this round.
      for (const j of labels(inside[i] & ~rows[i])) {
        if (!avoidLengths(rows, i, bit(j), depths)) return result('forced forbidden cycle');
        options.onEdge?.(i,j);
        rows[i] |= bit(j);
        rows[j] |= bit(i);
        inserted++;
        changed = true;
      }
    }
    if (!changed) return result('stable');
  }
  throw Error('monotone closure exceeded the finite bound');
}
