/** Verify compatible prime-residue covers of an initial Fibonacci-shift prefix. */
function smallPrimeSplit(budget, inputParity, count, threshold) {
  const fibonacci = [1, 2];
  while (fibonacci.at(-1) <= 50_000_000) {
    fibonacci.push(fibonacci.at(-1) + fibonacci.at(-2));
  }
  const shifts = new Set();
  for (const a of fibonacci) {
    for (const b of fibonacci) {
      const h = a + b * b;
      if ((a % 2 || b % 2) && h <= 50_000_000 && h % 2 !== inputParity) {
        shifts.add(h);
      }
    }
  }
  const points = [...shifts].sort((a, b) => a - b).slice(0, count);
  if (!Number.isInteger(budget) || budget < 0 || ![0, 1].includes(inputParity) ||
      !Number.isInteger(count) || count < 1 || count > 256 || points.length !== count) {
    throw new RangeError("Invalid number of divisors, parity, or finite prefix length");
  }
  const words = Math.ceil(count / 32);
  const factorCache = new Map();
  function oddPrimeFactors(difference) {
    if (factorCache.has(difference)) return factorCache.get(difference);
    let n = difference;
    const factors = [];
    while (n % 2 === 0) n /= 2;
    for (let q = 3; q * q <= n; q += 2) {
      if (n % q !== 0) continue;
      factors.push(q);
      while (n % q === 0) n /= q;
    }
    if (n > 1) factors.push(n);
    factorCache.set(difference, factors);
    return factors;
  }

  function bitCount32(x) {
    const pairs = x - ((x >>> 1) & 0x55555555);
    const nibbles = (pairs & 0x33333333) + ((pairs >>> 2) & 0x33333333);
    return Math.imul((nibbles + (nibbles >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
  }
  function intersectionSize(a, b) {
    let total = 0;
    for (let i = 0; i < words; i++) total += bitCount32(a[i] & b[i]);
    return total;
  }
  const residues = new Map();
  for (let i = 0; i < count; i++) {
    for (let j = 0; j < i; j++) {
      for (const q of oddPrimeFactors(points[i] - points[j])) {
        if (!residues.has(q)) residues.set(q, new Map());
        const table = residues.get(q);
        const residue = points[i] % q;
        if (!table.has(residue)) table.set(residue, new Uint32Array(words));
        const mask = table.get(residue);
        mask[i >>> 5] |= 1 << (i & 31);
        mask[j >>> 5] |= 1 << (j & 31);
      }
    }
  }
  const groups = [...residues].filter(([q]) => q > threshold).map(([prime, table]) => {
    const classes = [...table].sort((a, b) => a[0] - b[0]);
    const largest = Math.max(...classes.map(([, mask]) =>
      mask.reduce((total, word) => total + bitCount32(word), 0)));
    return {prime, classes, largest};
  }).sort((a, b) => b.largest - a.largest || a.prime - b.prime);

  // A remaining divisor may cover one arbitrary point using a fresh prime.
  // Gains above that baseline can come only from distinct multi-point groups.
  function sufficientCapacity(mask, slots, first, remaining) {
    let optimistic = slots;
    for (let g = first; g < groups.length && g < first + slots; g++) {
      optimistic += groups[g].largest - 1;
    }
    if (optimistic < remaining) return false;
    const largestGains = [];
    let capacity = slots;
    for (let g = first; g < groups.length; g++) {
      const group = groups[g];
      if (largestGains.length === slots && group.largest - 1 <= largestGains[0]) {
        return false;
      }
      let best = 0;
      for (const [, option] of group.classes) {
        best = Math.max(best, intersectionSize(option, mask));
        if (best === group.largest) break;
      }
      const gain = best - 1;
      if (gain <= 0 || (largestGains.length === slots && gain <= largestGains[0])) {
        continue;
      }
      if (largestGains.length === slots) capacity -= largestGains.shift();
      let pos = largestGains.length;
      while (pos > 0 && largestGains[pos - 1] > gain) pos--;
      largestGains.splice(pos, 0, gain);
      capacity += gain;
      if (capacity >= remaining) return true;
    }
    return false;
  }
  function isPrime(n) {
    if (n < 2) return false;
    for (let q = 2; q * q <= n; q++) if (n % q === 0) return false;
    return true;
  }
  const rejected = new Set();
  const witness = [];
  let nodes = 0;
  function descend(mask, remaining, slots, first) {
    if (remaining <= slots) {
      let nextPrime = Math.max(3, points.at(-1) + 1);
      for (let j = 0; j < count; j++) {
        if (((mask[j >>> 5] >>> (j & 31)) & 1) === 0) continue;
        while (!isPrime(nextPrime)) nextPrime++;
        witness.push([nextPrime++, points[j]]);
      }
      return true;
    }
    if (slots === 0 || first === groups.length) return false;
    const key = first + ":" + slots + ":" + mask.join(",");
    if (rejected.has(key)) return false;
    nodes++;
    if (sufficientCapacity(mask, slots, first, remaining)) {
      const group = groups[first];
      for (const [residue, option] of group.classes) {
        const covered = intersectionSize(option, mask);
        if (covered < 2) continue;
        const reduced = mask.map((word, i) => word & ~option[i]);
        witness.push([group.prime, residue]);
        if (descend(reduced, remaining - covered, slots - 1, first + 1)) return true;
        witness.pop();
      }
      if (descend(mask, remaining, slots, first + 1)) return true;
    }
    rejected.add(key);
    return false;
  }
  const mask = new Uint32Array(words).fill(0xffffffff);
  if (count%32) mask[words-1] = 2**(count%32)-1;
  const small = [];
  for (let p=3; p<=threshold; p+=2) if(isPrime(p)) {
    const options=Array.from({length:p},()=>new Uint32Array(words));
    for(let i=0;i<count;i++)options[points[i]%p][i>>>5]|=1<<(i&31);
    small.push([p,options]);
  }
  const path=[];
  let tails=0;
  function split(index,remaining,left,slots) {
    if(slots<0)return false;
    if(index===small.length){ tails++; return descend(remaining,left,slots,0); }
    const [p,options]=small[index];
    for(let r=0;r<p;r++){
      const hits=intersectionSize(remaining,options[r]);
      const reduced=remaining.map((word,j)=>word&~options[r][j]);
      path.push([p,r,hits]);
      if(split(index+1,reduced,left-hits,slots-(hits>0?1:0)))return true;
      path.pop();
    }
    return false;
  }
  const possible=split(0,mask,count,budget);
  return {budget,inputParity,count,bound:points.at(-1),threshold,possible,tails,nodes,path,witness};
}
console.log(JSON.stringify(smallPrimeSplit(12,0,88,13)));
