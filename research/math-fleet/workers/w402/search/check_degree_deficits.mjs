/** Independently test degree deficiency and vertex peeling on every graph through order seven. */
export function checkDegreeBudgets(maxOrder = 7) {
  const reports = [];
  for (let n = 2; n <= maxOrder; n++) {
    const pairs = [];
    for (let left = 0; left < n; left++) {
      for (let right = left + 1; right < n; right++) pairs.push([left, right]);
    }
    const graphs = 2 ** pairs.length;
    const neighbors = new Uint16Array(n);
    const degrees = new Uint8Array(n);
    const report = {n, graphs, low_deletions: 0, budget_two: 0, budget_four: 0,
      nonempty_cores: 0, core_orders: {}};
    let previous = 0;
    for (let ordinal = 0; ordinal < graphs; ordinal++) {
      const mask = ordinal ^ (ordinal >>> 1);
      if (ordinal > 0) {
        const bit = 31 - Math.clz32(mask ^ previous);
        const [left, right] = pairs[bit];
        const delta = (mask & (1 << bit)) ? 1 : -1;
        neighbors[left] ^= 1 << right;
        neighbors[right] ^= 1 << left;
        degrees[left] += delta;
        degrees[right] += delta;
      }
      previous = mask;
      const deficit = degrees.reduce((sum, degree) => sum + Math.max(0, 3 - degree), 0);
      if (deficit <= 2) report.budget_two++;
      if (deficit <= 4) report.budget_four++;
      for (let removed = 0; removed < n; removed++) {
        if (degrees[removed] > 1) continue;
        report.low_deletions++;
        let next = 0;
        for (let v = 0; v < n; v++) {
          if (v === removed) continue;
          const lost = (neighbors[removed] >>> v) & 1;
          next += Math.max(0, 3 - (degrees[v] - lost));
        }
        if (next + 1 > deficit) throw Error("deleting a low-degree vertex failed to lower the budget");
      }
      if (n < 3 || deficit > 4) continue;
      const current = degrees.slice();
      let live = (1 << n) - 1;
      let changed = true;
      while (changed) {
        changed = false;
        for (let v = 0; v < n; v++) {
          if (!(live & (1 << v)) || current[v] >= 2) continue;
          live ^= 1 << v;
          for (let adjacent = neighbors[v] & live; adjacent; adjacent &= adjacent - 1) {
            const neighbor = 31 - Math.clz32(adjacent & -adjacent);
            current[neighbor]--;
          }
          changed = true;
        }
      }
      let order = 0;
      let remainingDeficit = 0;
      for (let v = 0; v < n; v++) {
        if (!(live & (1 << v))) continue;
        if (current[v] < 2) throw Error("a retained vertex has degree below two");
        order++;
        remainingDeficit += Math.max(0, 3 - current[v]);
      }
      if (order < 3 || remainingDeficit > deficit) throw Error("invalid retained core");
      report.nonempty_cores++;
      report.core_orders[order] = (report.core_orders[order] || 0) + 1;
    }
    reports.push(report);
  }
  return reports;
}

console.log(JSON.stringify(checkDegreeBudgets(), null, 2));
