// Run with node coefficient-filter-regression.mjs from any directory.
function checkCoefficientFilters() {
  const abs = n => n < 0n ? -n : n;
  const pow10 = k => 10n ** BigInt(k);
  const triangular = n => n * (n + 1n) / 2n;
  const euclidean = (n, m) => (n % m + m) % m;
  const floor = (n, m) => (n - euclidean(n, m)) / m;
  const physical = word => {
    let mask = 1023;
    for (const char of word) {
      const digit = Number(char);
      mask = ((mask << digit) | (mask >> digit)) & 1023;
    }
    return mask !== 0;
  };
  const require = (claim, message) => { if (!claim) throw Error(message); };
  const evaluate = (a, x) => a.reduceRight((sum, item) => sum * x + item, 0n);
  const doubled = a => {
    const q = Array(2*a.length-1).fill(0n);
    for (let i = 0; i < a.length; i++) {
      q[i] += a[i];
      for (let j = 0; j < a.length; j++) q[i+j] += a[i]*a[j];
    }
    return q;
  };
  const stats = {
    polynomials: 0, targets: 0, prefix0: 0, prefix1: 0, suffix: 0,
    zeroSuffix: 0, windows: 0, negativeWindowArguments: 0,
    incoming0: 0, incoming1: 0, physicalWindows: 0, slopeChecks: 0
  };
  const starts = [-88,-44,-43,-2,-1,0,1,2,42,43,87];
  const leads = [1,2,8,314,372];
  const interiors = [[], ...[-3,0,4].map(x => [x])];
  for (const x of [-3,0,4]) for (const y of [-3,0,4]) interiors.push([x,y]);
  const H = 400;
  const width = String(20*H+1).length;
  for (const first of starts) for (const inside of interiors) for (const last of leads) {
    stats.polynomials++;
    const a = [first,...inside,last].map(BigInt);
    const e = a.length-1;
    const q2 = doubled(a);
    const q = q2.map((z, i) => z*pow10(i)/2n);
    require(q2[0] % 2n === 0n, 'nonintegral constant');
    const sum = q2.slice(0, -1).reduce((s, z) => s + abs(z), 0n);
    const norm = q.reduce((s, z) => abs(z) > s ? abs(z) : s, 0n);
    const constant = triangular(a[0]);
    const leading = 5n * a[e] ** 2n;
    for (let j = e-1; j >= 0; j--) {
      const changed = [...a];
      changed[j] += 1n;
      const scale = pow10(e+j);
      require((doubled(changed)[e+j] - q2[e+j])*scale/2n === scale*a[e], 'incorrect slope');
      stats.slopeChecks++;
    }
    for (let k = 1; k <= 15; k++) {
      stats.targets++;
      const x = pow10(k), K = k-1, base = pow10(K);
      const target = triangular(evaluate(a,x));
      const targetWord = String(target);
      const admissible = physical(targetWord);
      if (x > 5n*sum) {
        const head = target / pow10(2*e*k-1);
        require(head === leading || head === leading-1n, 'wrong leading block');
        require(targetWord.startsWith(String(head)), 'lost decimal prefix');
        require(!admissible || physical(String(head)), 'nonphysical prefix of physical word');
        if (head === leading) stats.prefix0++; else stats.prefix1++;
      }
      if (K >= 1 && constant < base) {
        require(target % base === constant, 'wrong terminal residue');
        require(targetWord.endsWith(String(constant)), 'lost decimal suffix');
        require(!admissible || physical(String(constant)), 'nonphysical suffix of physical word');
        stats.suffix++;
        if (constant === 0n) stats.zeroSuffix++;
      }
      if (base <= norm+1n) continue;
      let borrow = 0n;
      for (let i = 0; i < 2*e; i++) {
        const argument = q[i]-borrow;
        const block = euclidean(argument,base);
        require(target / base**BigInt(i) % base === block, 'incorrect signed block');
        if (i >= e) {
          const A = pow10(i)*a[e];
          const b = String(A).length-1;
          if (K >= b+width) {
            const modulus = pow10(width);
            const window = euclidean(floor(argument,pow10(b)),modulus);
            require(window === block / pow10(b) % modulus, 'wrong physical window');
            const word = String(window).padStart(width,'0');
            require(targetWord.slice(-(K*i+b+width),-(K*i+b)) === word, 'wrong window position');
            require(!admissible || physical(word), 'nonphysical window of physical word');
            stats.windows++;
            if (argument < 0n) stats.negativeWindowArguments++;
            if (borrow === 0n) stats.incoming0++; else stats.incoming1++;
            if (admissible) stats.physicalWindows++;
          }
        }
        borrow = argument < 0n ? 1n : 0n;
      }
    }
  }
  for (const value of Object.values(stats)) require(value > 0, 'an intended regime was not exercised');
  return stats;
}

console.log(JSON.stringify(checkCoefficientFilters()));
