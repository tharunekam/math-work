async function findWitness(cutoff, length) {
  if (!Number.isInteger(cutoff) || !Number.isInteger(length) || cutoff < 5 || length < 1) {
    throw Error("positive integer target and cutoff at least five required");
  }
  const primes = [];
  for (let candidate = 2; candidate <= cutoff; candidate++) {
    let prime = true;
    for (let divisor = 2; divisor * divisor <= candidate; divisor++) {
      if (candidate % divisor === 0) { prime = false; break; }
    }
    if (prime) primes.push(candidate);
  }
  const moduli = primes.slice(3);
  if (moduli.length >= 30) throw Error("at most 29 unassigned prime variables supported");
  function population(word) {
    word -= (word >>> 1) & 0x55555555;
    word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
    return Math.imul((word + (word >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
  }
  function lowBits(count) { return count >= 32 ? 0xffffffff : 2 ** Math.max(count, 0) - 1; }
  let total = 0;
  for (const parity of [1, 0]) for (let mod3 = 0; mod3 < 3; mod3++) for (let mod5 = 0; mod5 < 5; mod5++) {
    const support = [];
    const buckets = moduli.map(prime => Array.from({length:3}, () => new Uint32Array(prime)));
    for (let n = 1; n <= length; n++) {
      if (n % 2 === parity || n % 3 === mod3 || n % 5 === mod5) continue;
      const index = support.length;
      if (index >= 96) throw Error("residual support exceeds 96 sites");
      for (let i = 0; i < moduli.length; i++) {
        buckets[i][Math.floor(index / 32)][n % moduli[i]] |= 1 << (index % 32);
      }
      support.push(n);
    }
    const chosen = Array(moduli.length).fill(0);
    let nodes = 0;
    function search(first, middle, last, active, free) {
      nodes++;
      const needed = population(first) + population(middle) + population(last);
      if (needed === 0) return true;
      let capacity = population(free), pick = -1, best = -1, least = Infinity;
      for (let i = 0; i < moduli.length; i++) {
        if (!(active & (1 << i))) continue;
        const rows = buckets[i];
        let maximum = 1, several = 0;
        for (let residue = 0; residue < moduli[i]; residue++) {
          const count = population(rows[0][residue] & first)
            + population(rows[1][residue] & middle)
            + population(rows[2][residue] & last);
          if (count > 1) { several++; maximum = Math.max(maximum, count); }
        }
        capacity += maximum;
        if (several === 0) {
          active ^= 1 << i;
          free |= 1 << i;
        } else if (maximum > best || (maximum === best && several < least)) {
          pick = i; best = maximum; least = several;
        }
      }
      if (capacity < needed) return false;
      if (pick < 0) {
        const words = [first, middle, last];
        const remaining = support.filter((_, j) => words[Math.floor(j / 32)] & (1 << (j % 32)));
        const variables = moduli.map((_, i) => i).filter(i => free & (1 << i));
        if (remaining.length > variables.length) throw Error("invalid singleton capacity");
        remaining.forEach((n, j) => { chosen[variables[j]] = n % moduli[variables[j]]; });
        return true;
      }
      const required = needed - capacity + best, rest = active ^ (1 << pick);
      const options = [], rows = buckets[pick];
      for (let residue = 0; residue < moduli[pick]; residue++) {
        const a = rows[0][residue] & first, b = rows[1][residue] & middle, c = rows[2][residue] & last;
        const size = population(a) + population(b) + population(c);
        if (size >= required) options.push({residue, a, b, c, size});
      }
      options.sort((a, b) => b.size - a.size || a.residue - b.residue);
      let triedEmpty = false;
      for (const option of options) {
        if (option.size === 0) {
          if (triedEmpty) continue;
          triedEmpty = true;
        }
        chosen[pick] = option.residue;
        if (search(first ^ option.a, middle ^ option.b, last ^ option.c, rest, free)) return true;
      }
      return false;
    }
    const success = search(lowBits(support.length), lowBits(support.length - 32),
      lowBits(support.length - 64), (1 << moduli.length) - 1, 0);
    total += nodes;
    console.error(JSON.stringify({cutoff, profile:[parity, mod3, mod5], nodes, total, success}));
    if (success) {
      const residues = [parity, mod3, mod5, ...chosen];
      for (let n = 1; n <= length; n++) {
        if (!primes.some((p, i) => n % p === residues[i])) throw Error("a reported covering has a hole");
      }
      return {cutoff, length, primes, residues, total, nodes};
    }
    await new Promise(resolve => setImmediate(resolve));
  }
  throw Error("every exact residue profile was infeasible");
}

findWitness(Number(process.argv[2]),Number(process.argv[3])).then(r => process.stdout.write(JSON.stringify(r,null,2)+"\n"));
