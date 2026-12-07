export function replayProjectionCertificate(input, exceptions) {
  const {width, height, labels} = input;
  const n = labels.length;
  if (![width, height, ...labels].every(v => Number.isSafeInteger(v) && v > 0) ||
      !labels.every((value, i) => i === 0 || labels[i - 1] < value) ||
      labels.reduce((area, k) => area + k * (k + 1), 0) !== width * height ||
      !exceptions.length) throw Error("Invalid inventory or empty certificate");

  const bits = labels.map((_, i) => 1n << BigInt(i));
  const full = (1n << BigInt(n)) - 1n;
  const spans = labels.flatMap(k => [k, k + 1]);
  const rises = labels.flatMap(k => [k + 1, k]);
  const reports = exceptions.map(() => ({boundaries: 0, visits: 0, finishable: 0}));
  const recorded = exceptions.map(list => new Set(list));
  const survivors = exceptions.map(() => []);

  function eachRefill(available, remainingWidth, demand, visit) {
    const eligible = [];
    const attainable = [1n];
    for (let i = 0; i < n; i++) {
      if (!(available & bits[i]) || labels[i] > demand || labels[i] > remainingWidth) continue;
      eligible.push(i);
      const before = attainable.at(-1);
      let after = before;
      for (const code of [2 * i, 2 * i + 1]) {
        if (spans[code] <= remainingWidth) after |= before << BigInt(rises[code]);
      }
      attainable.push(after);
    }
    const group = [];
    function choose(j, left) {
      if (!left) return visit(group);
      if (!j || !((attainable[j] >> BigInt(left)) & 1n)) return false;
      const i = eligible[j - 1];
      for (const code of [2 * i + 1, 2 * i]) {
        if (spans[code] > remainingWidth || rises[code] > left) continue;
        group.push(code);
        const complete = choose(j - 1, left - rises[code]);
        group.pop();
        if (complete) return true;
      }
      return choose(j - 1, left);
    }
    return choose(eligible.length, demand);
  }

  function rightBoundaryIndex(right) {
    if (right === null) return null;
    const endAllowed = Array(2 * n).fill(0n);
    const usedForbidden = Array(n).fill(0n);
    right.forEach(({group}, j) => {
      const flag = 1n << BigInt(j);
      for (const code of group) {
        endAllowed[code] |= flag;
        usedForbidden[code >> 1] |= flag;
      }
    });
    return {all: (1n << BigInt(right.length)) - 1n, endAllowed, usedForbidden};
  }

  function checkRoot(rank, first, right) {
    const report = reports[rank];
    report.boundaries++;
    function place(events, available, start, allowed, group) {
      const ends = events.slice();
      ends[start] = 0;
      for (const code of group) {
        const i = code >> 1, end = start + spans[code];
        ends[end] += rises[code];
        available -= bits[i];
        if (right) allowed &= end === width ? right.endAllowed[code] : ~right.usedForbidden[i];
      }
      if (!allowed) return false;
      let x = start + 1;
      while (x < width && ends[x] === 0) x++;
      if (x === width) return available === 0n && ends[x] === height;
      report.visits++;
      return eachRefill(available, width - x, ends[x],
        next => place(ends, available, x, allowed, next));
    }
    if (place(new Float64Array(width + 1), full, 0, right ? right.all : -1n, first)) {
      report.finishable++;
      throw Error("A complete projection survives a claimed exclusion");
    }
  }

  const suffix = Array(n + 1).fill(1n);
  for (let i = n - 1; i >= 0; i--) {
    const previous = suffix[i + 1];
    let next = previous;
    for (const code of [2 * i, 2 * i + 1]) {
      if (spans[code] <= width) next |= previous << BigInt(rises[code]);
    }
    suffix[i] = next;
  }
  let ordinal = 0;
  const boundary = [];
  function enumerateFirst(i, left) {
    if (!left) {
      const id = ordinal++;
      if (recorded[0].has(id)) survivors[0].push({id, group: boundary.slice()});
      else checkRoot(0, boundary, null);
      return;
    }
    if (i === n || !((suffix[i] >> BigInt(left)) & 1n)) return;
    enumerateFirst(i + 1, left);
    for (const code of [2 * i, 2 * i + 1]) {
      if (spans[code] > width || rises[code] > left) continue;
      boundary.push(code);
      enumerateFirst(i + 1, left - rises[code]);
      boundary.pop();
    }
  }
  enumerateFirst(0, height);
  for (let rank = 1; rank < exceptions.length; rank++) {
    const previous = survivors[rank - 1], right = rightBoundaryIndex(previous);
    for (const start of previous) {
      if (recorded[rank].has(start.id)) survivors[rank].push(start);
      else checkRoot(rank, start.group, right);
    }
  }
  for (let rank = 0; rank < exceptions.length; rank++) {
    if (survivors[rank].length !== exceptions[rank].length)
      throw Error("Duplicate, out-of-range, or non-nested boundary ordinal");
  }
  const final = survivors.at(-1);
  for (const a of final) for (const b of final) {
    const conflict = a.group.some(code => spans[code] < width &&
      b.group.some(other => (other >> 1) === (code >> 1)));
    if (!conflict) throw Error("A compatible opposite boundary pair remains");
  }
  return {ordinal, rootReports: reports, residual: final, independent: true};
}
