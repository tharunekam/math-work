function joint(x, offsets, u) {
  const primes = [2, 3, 5, 7, 11, 13, 17, 19].filter(p => p <= x);
  const old = primes.filter(p => p <= u);
  const late = primes.filter(p => p > u);
  const P = primes.reduce((a,b) => a*b, 1);
  const Q = old.reduce((a,b) => a*b, 1);
  const mod = (n,p) => (n%p+p)%p;
  if (new Set(offsets).size !== offsets.length) throw Error("overlapping coordinates");
  const lifts = new Uint8Array(P).fill(1);
  for (const p of primes) for (let n = 0; n < P; n += p) lifts[n] = 0;
  let tests = 0, absent = 0, zeroHole = 0, marginalNonproduct = 0;
  const fibers = [];
  for (let a = 0; a < Q; a++) {
    const sites = offsets.filter(n => old.every(p => mod(a+n,p) !== 0));
    if (sites.length >= 26) throw Error("mask limit");
    const m = 1 << sites.length, count = Array(m).fill(0), multiples = Array(m).fill(0);
    const deltas = sites.map(n => mod(n,P));
    for (let b = a; b < P; b += Q) {
      let mask = 0;
      for (let i = 0; i < deltas.length; i++) {
        const j = b + deltas[i];
        if (lifts[j < P ? j : j-P]) mask |= 1 << i;
      }
      count[mask]++;
    }
    for (let mask = 0; mask < m; mask++) {
      let ways = 1;
      for (const p of late) {
        const classes = new Set();
        for (let i = 0; i < sites.length; i++) if (mask & (1 << i)) classes.add(mod(sites[i],p));
        ways *= p - classes.size;
      }
      multiples[mask] = ways;
    }
    for (let bit = 1; bit < m; bit *= 2)
      for (let mask = 0; mask < m; mask++) if (!(mask & bit)) multiples[mask] -= multiples[mask | bit];
    if (!count.every((v,i) => v === multiples[i])) throw Error("CRT and Mobius counts disagree");
    if (count.reduce((a,b) => a+b,0) !== P/Q) throw Error("invalid total");
    const missing = count.filter(v => v === 0).length;
    let leftMask = 0;
    sites.forEach((n,i) => { if (n < 0) leftMask |= 1 << i; });
    let leftEmpty = 0, rightEmpty = 0;
    for (let i=0;i<m;i++) {
      if (!(i & leftMask)) leftEmpty += count[i];
      if (!(i & ((m-1)^leftMask))) rightEmpty += count[i];
    }
    if (BigInt(count[0])*BigInt(P/Q) !== BigInt(leftEmpty)*BigInt(rightEmpty)) marginalNonproduct++;
    fibers.push({phase:a,sites,patterns:m,missing,empty:count[0],leftEmpty,rightEmpty});
    tests += m; absent += missing; zeroHole += count[0];
  }
  return {x,u,P,Q,offsets,tests,absent,emptyTranslations:zeroHole,nonproductFibers:marginalNonproduct,fibers};
}
function report() {
  const offsets = [...Array.from({length:9},(_,i)=>-73+i), ...Array.from({length:13},(_,i)=>1025+i)];
  return [11,13,17,19].map(x => joint(x,offsets,5));
}
console.log(JSON.stringify(report(),null,2));
