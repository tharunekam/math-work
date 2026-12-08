/** Integer replay for a complete residue tree and its pinned affine images at cutoff 157. */
export function verifyTree(label, record) {
  const primes = [];
  for (let n = 2; n <= 157; n++) {
    if (primes.every(p => n % p !== 0)) primes.push(n);
  }
  const root = [0, ...label.split("-").map(Number)];
  if (record.cutoff !== 157 || record.length !== 476 || root.length !== 5 ||
      root.some((x, i) => !Number.isInteger(x) || x < 0 || x >= primes[i]) ||
      JSON.stringify(record.profile) !== JSON.stringify(root)) throw Error("certificate domain: " + label);
  const stats = {splits: 0, leaves: 0, weighted_sites: 0, least_margin: null};
  function visit(node, fixed) {
    if (node.children) {
      const p = primes[fixed.length];
      if (node.prime !== p || node.children.length !== p) throw Error("missing split residue");
      stats.splits++;
      node.children.forEach((child, r) => visit(child, [...fixed, r]));
      return;
    }
    if (node.type !== "weights" || !Array.isArray(node.sites)) throw Error("bad leaf");
    const used = new Set();
    let total = 0n, capacity = 0n;
    const weights = node.sites.map(([n, weight]) => {
      if (!Number.isSafeInteger(weight) || weight < 1 || !Number.isInteger(n) ||
          n < 1 || n > 476 || used.has(n) || fixed.some((r, i) => n % primes[i] === r)) {
        throw Error("invalid weighted site");
      }
      used.add(n);
      const w = BigInt(weight);
      total += w;
      return [n, w];
    });
    for (const p of primes.slice(fixed.length)) {
      const bins = Array(p).fill(0n);
      for (const [n, w] of weights) bins[n % p] += w;
      capacity += bins.reduce((a, b) => a < b ? b : a);
    }
    const gap = total - capacity;
    if (gap <= 0n || gap > BigInt(Number.MAX_SAFE_INTEGER)) throw Error("invalid margin");
    stats.leaves++;
    stats.weighted_sites += weights.length;
    stats.least_margin = Math.min(stats.least_margin ?? Infinity, Number(gap));
  }
  visit(record.tree, root);
  return stats;
}

export function verifyImages(label, plan) {
  if (!plan.representatives.includes(label)) throw Error("unknown source representative");
  const primes = [];
  for (let n = 2; n <= 157; n++) if (primes.every(p => n % p !== 0)) primes.push(n);
  const profile = s => [0, ...s.split("-").map(Number)];
  const source = profile(label), targets = [];
  let sites = 0;
  for (const edge of plan.transports.filter(e => e.source === label)) {
    if (![-1, 1].includes(edge.sign) || !Number.isSafeInteger(edge.shift)) throw Error("bad affine map");
    const target = profile(edge.target);
    let count = 0;
    for (let n = 1; n <= 476; n++) {
      if (source.some((r, i) => n % primes[i] === r)) continue;
      const m = edge.sign * n + edge.shift;
      if (m < 1 || m > 476 || target.some((r, i) => m % primes[i] === r) ||
          primes.some(p => (edge.sign * (m % p - edge.shift) - n) % p !== 0)) throw Error("invalid residue pullback");
      count++;
    }
    if (count * primes.length !== edge.checks) throw Error("wrong pullback count");
    sites += count;
    targets.push(edge.target);
  }
  return {targets, transported_surviving_sites: sites, inverse_checks: sites * primes.length};
}
