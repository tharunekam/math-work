// Each label k contributes one interval of length k or k+1 along x.
// Its height is the other dimension. Every unit column must have height H.
export function solveProjection(input, budgets) {
  const {width, height, labels} = input;
  if (!Number.isSafeInteger(input.margin) || input.margin < 1) throw Error('Supply a proved positive boundary margin, or use 1');
  if (![width, height, ...labels].every(x => Number.isSafeInteger(x) && x > 0))
    throw Error("Positive integer dimensions required");
  if (!labels.every((k, i) => i === 0 || labels[i - 1] < k))
    throw Error("Labels must be strictly increasing");
  if (labels.reduce((s,k) => s + k*(k+1), 0) !== width * height)
    throw Error("The proposed inventory has the wrong area");

  const n = labels.length;
  const bit = i => 1n << BigInt(i);
  const full = bit(n) - 1n;
  const widths = labels.flatMap(k => [k, k + 1]);
  const heights = labels.flatMap(k => [k + 1, k]);
  const boundaryMask=labels.reduce((m,k,i)=>k>=input.margin?m|bit(i):m,0n);
  const rounds = [];
  let active = null;
  let witness = null;

  function eachSubset(available, remainingWidth, demand, visit) {
    const sums = Array(n + 1).fill(1n);
    const keep = bit(demand + 1) - 1n;
    for (let i = n - 1; i >= 0; i--) {
      const previous = sums[i + 1];
      let next = previous;
      if (available & bit(i)) {
        for (const c of [2*i, 2*i+1]) {
          if (widths[c] <= remainingWidth) next |= previous << BigInt(heights[c]);
        }
      }
      sums[i] = next & keep;
    }
    const group = [];
    function choose(i, left) {
      if (left === 0) return visit(group);
      if (i === n || !(sums[i] & bit(left))) return false;
      if (choose(i + 1, left)) return true;
      if (!(available & bit(i))) return false;
      for (const c of [2*i, 2*i+1]) {
        if (heights[c] > left || widths[c] > remainingWidth) continue;
        group.push(c);
        const stop = choose(i + 1, left - heights[c]);
        group.pop();
        if (stop) return true;
      }
      return false;
    }
    return choose(0, demand);
  }

  // Fast necessary check specialized to the generally small first release.
  function canStart(available, remainingWidth, demand) {
    let possible = 1n;
    const keep = bit(demand + 1) - 1n;
    for (let i = 0; i < n && labels[i] <= demand; i++) {
      if (!(available & bit(i))) continue;
      const previous = possible;
      for (const c of [2*i, 2*i+1])
        if (widths[c] <= remainingWidth && heights[c] <= demand)
          possible |= previous << BigInt(heights[c]);
      possible &= keep;
      if (possible & bit(demand)) return true;
    }
    return false;
  }

  for (const limit of budgets) {
    const right = active;
    const allEnds = right ? bit(right.length) - 1n : -1n;
    const byLabel = Array(n).fill(0n);
    const byOrientation = Array(2*n).fill(0n);
    if (right) right.forEach(({group}, j) => {
      for (const c of group) {
        byLabel[c >> 1] |= bit(j);
        byOrientation[c] |= bit(j);
      }
    });
    const nextRound = [];
    const stats = {tested: 0, firstFeasible: 0, closed: 0, nodes: 0, deferred: 0};
    function searchRoot(id, initialGroup) {
      stats.tested++;
      let usedNodes = 0;
      let deferred = false;
      const trail = [];
      const starts = initialGroup.map(c => widths[c]);
      const first = Math.min(...starts);
      const initialDemand = initialGroup.reduce((a,c) => a + (widths[c] === first ? heights[c] : 0), 0);
      const initialAvailable = initialGroup.reduce((v,c) => v & ~bit(c >> 1), full);
      if (first < width && !canStart(initialAvailable, width-first, initialDemand)) {
        stats.closed++;
        return false;
      }
      stats.firstFeasible++;

      function place(events, available, x, permitted, group) {
        const next = events.slice();
        next[x] = 0;
        for (const c of group) {
          const i = c >> 1;
          const end = x + widths[c];
          if ((x === 0 || end === width) && labels[i] < input.margin || x > 0 && x < input.margin || end < width && width-end < input.margin) return false;
          available &= ~bit(i);
          next[end] += heights[c];
          if (right) permitted &= end === width ? byOrientation[c] : ~byLabel[i];
        }
        if (!permitted) return false;
        trail.push([x, group.slice()]);
        let t = x + 1;
        while (t < width && next[t] === 0) t++;
        let stop = false;
        if (t === width) {
          if (available === 0n && next[t] === height) {
            witness = trail.map(([start, codes]) => [start, codes.slice()]);
            stop = true;
          }
        } else if (usedNodes >= limit) {
          deferred = true;
          stop = true;
        } else {
          usedNodes++;
          if (canStart(available, width-t, next[t]))
            stop = eachSubset(available, width-t, next[t],
              g => place(next, available, t, permitted, g));
        }
        trail.pop();
        return stop;
      }

      place(new Int32Array(width+1), full, 0, allEnds, initialGroup);
      stats.nodes += usedNodes;
      if (deferred) {
        stats.deferred++;
        nextRound.push({id, group: initialGroup.slice()});
      } else if (!witness) stats.closed++;
      return !!witness;
    }

    if (active) {
      for (const {id,group} of active) if (searchRoot(id, group)) break;
    } else {
      let ordinal = 0;
      eachSubset(boundaryMask, width, height, g => searchRoot(ordinal++, g));
    }
    rounds.push({limit, stats, pending: nextRound.map(p => p.id)});
    if (witness) return {status: "projection", witness, rounds};
    active = nextRound;
    const canJoin = (a,b) => a.group.every(c => widths[c] === width ||
      b.group.every(d => (c >> 1) !== (d >> 1)));
    // For large lists defer this optional filter to the next budgeted round.
    if (active.length <= 2000 && !active.some(a => active.some(b => canJoin(a,b))))
      return {status: "excluded", rounds, remaining: active};
  }
  return {status: "incomplete", rounds, remaining: active};
}
