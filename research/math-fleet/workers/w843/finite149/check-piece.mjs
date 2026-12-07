import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

export function checkPiece(data, cutoff = 149, width = 432) {
  const primes = Array.from({length: cutoff - 1}, (_, i) => i + 2).filter(p => {
    for (let d = 2; d * d <= p; d++) if (p % d === 0) return false;
    return true;
  });
  if (data.cutoff !== cutoff || data.length !== width || data.profile.length !== 5 ||
      data.profile[0] !== 0 || data.profile.some((r, i) =>
        !Number.isInteger(r) || r < 0 || r >= primes[i])) {
    throw new Error("invalid width or fixed residues");
  }
  const result = {splits: 0, leaves: 0, arms: 0, least_margin: null, max_weight: 0, weighted_sites: 0};
  function visit(node, fixed) {
    if (node.prime !== undefined) {
      const p = node.prime;
      if (!primes.includes(p) || fixed.has(p) || !Array.isArray(node.children) || node.children.length !== p) {
        throw new Error("incomplete prime disjunction");
      }
      result.splits++;
      result.arms += p;
      node.children.forEach((subtree, residue) => visit(subtree, new Map([...fixed, [p, residue]])));
      return;
    }
    if (node.type !== "weights" || !Array.isArray(node.sites) || !node.sites.length) {
      throw new Error("missing weighted obstruction");
    }
    const weights = new Map();
    for (const [site, weight] of node.sites) {
      if (!Number.isInteger(site) || site < 1 || site > data.length || weights.has(site) ||
          !Number.isSafeInteger(weight) || weight < 1 || [...fixed].some(([p, r]) => site % p === r)) {
        throw new Error("invalid site or weight");
      }
      weights.set(site, BigInt(weight));
      result.max_weight = Math.max(result.max_weight, weight);
    }
    const mass = [...weights.values()].reduce((a, b) => a + b, 0n);
    let capacity = 0n;
    for (const p of primes.filter(p => !fixed.has(p))) {
      const bins = Array(p).fill(0n);
      for (const [site, weight] of weights) bins[site % p] += weight;
      capacity += bins.reduce((a, b) => a > b ? a : b, 0n);
    }
    if (mass <= capacity) throw new Error("the remaining classes could cover this mass");
    const margin = Number(mass - capacity);
    result.least_margin = Math.min(result.least_margin ?? margin, margin);
    result.leaves++;
    result.weighted_sites += weights.size;
  }
  visit(data.tree, new Map(data.profile.map((r, i) => [primes[i], r])));
  if (result.leaves !== 1 + result.arms - result.splits) throw new Error("incomplete tree");
  return {cutoff: data.cutoff, length: data.length, fixed_residues: data.profile,
    complete_obstruction_for_these_residues: true, whole_upper_bound: false, proof: result};
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const source = JSON.parse(readFileSync(process.argv[2], "utf8"));
  process.stdout.write(JSON.stringify(checkPiece(source), null, 2) + "\n");
}
