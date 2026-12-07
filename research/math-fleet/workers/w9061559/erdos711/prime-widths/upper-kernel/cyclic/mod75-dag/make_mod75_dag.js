"use strict";

const primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];

function count(bits) {
  let n = 0;
  for (; bits; bits &= bits - 1n) n++;
  return n;
}

function makeCertificate() {
  const modulus = 75, width = 111;
  const bit = Array.from({length: modulus}, (_, i) => 1n << BigInt(i));
  const residues = x => bit.flatMap((b, i) => (x & b) ? [i] : []);
  const phases = primes.map(p => bit.map((_, start) => {
    let mask = 0n;
    for (let j = 0; j < Math.floor(width/p); j++) mask |= bit[(start+j*p)%modulus];
    return mask;
  }));
  const seeds = [];
  for (let k = 2; k <= primes.length; k++) {
    for (let h = 0; h <= primes.length - k; h++) {
      const base = phases[h][0], budget = k - 1 - count(base);
      if (budget < 0) continue;
      const rows = [];
      let required = k;
      for (let i = h; i < primes.length; i++) {
        const masks = new Set();
        for (const phase of phases[i]) {
          const missing = phase & ~base;
          if (count(missing) <= budget) masks.add(missing);
        }
        if (masks.has(0n)) required--;
        else if (masks.size) rows.push({prime: primes[i], masks: [...masks]});
      }
      rows.sort((a,b) => a.masks.length - b.masks.length || a.prime - b.prime);
      const nodes = [], visited = new Map();
      const order = rows.map(row => row.prime);
      function reject(i, need, x) {
        if (need <= 0) throw Error("Counterexample encountered");
        if (need > rows.length-i) return -1;
        const key = i + ":" + need + ":" + x;
        if (visited.has(key)) return visited.get(key);
        const children = [];
        if (need <= rows.length-i) {
          const masks = rows[i].masks;
          if (masks.some(t => (t & x) === t)) {
            children.push(reject(i+1, need-1, x));
          } else {
            const next = new Set();
            for (const t of masks) {
              const u = t | x;
              if (count(u) <= budget) next.add(u);
            }
            const targets = [...next].sort((a,b) => a < b ? -1 : a > b ? 1 : 0);
            for (const u of targets) children.push(reject(i+1, need-1, u));
            if (need < rows.length-i) children.push(reject(i+1, need, x));
          }
        }
        const id = nodes.length;
        nodes.push([i, need, residues(x), children]);
        visited.set(key, id);
        return id;
      }
      const root = reject(0, required, 0n);
      seeds.push({k, prime: primes[h], order, root, nodes});
    }
  }
  return {schema: "cyclic-row-rejection-1", modulus, width, seeds};
}

if (typeof module !== "undefined" && require.main === module) {
  process.stdout.write(JSON.stringify(makeCertificate()) + "\n");
}
