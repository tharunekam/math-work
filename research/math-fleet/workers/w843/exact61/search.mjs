// Enumerate residue covers using an exact branch on each multiple-site row.
const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61];
const tail = primes.slice(3);
const mask32 = (1n << 32n) - 1n;
function pop32(v) {
  v -= (v >>> 1) & 0x55555555;
  v = (v & 0x33333333) + ((v >>> 2) & 0x33333333);
  return (((v + (v >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}
function count(bits) {
  return pop32(Number(bits & mask32)) + pop32(Number(bits >> 32n));
}
function profile(length, residues) {
  const sites = [];
  const classes = tail.map(p => Array(p).fill(0n));
  for (let n = 1; n <= length; n++) {
    if (residues.some((r, i) => n % primes[i] === r)) continue;
    const bit = 1n << BigInt(sites.length);
    for (let i = 0; i < tail.length; i++) classes[i][n % tail[i]] |= bit;
    sites.push(n);
  }
  if (sites.length > 64) throw Error("window exceeds the two-word population counter");
  const rows = classes.map(rs => rs.map((bits,r) => [bits,r]).filter(([b]) => count(b) >= 2));
  let nodes = 0;
  function cover(left, remaining, single) {
    nodes++;
    const n = count(left);
    if (n <= pop32(remaining | single)) {
      const result = Array(tail.length).fill(0);
      let available = remaining | single;
      for (let j = 0; j < sites.length; j++) {
        if ((left & (1n << BigInt(j))) === 0n) continue;
        const p = 31 - Math.clz32(available & -available);
        result[p] = sites[j] % tail[p];
        available &= available - 1;
      }
      return result;
    }
    let capacity = pop32(single), best = -1, largest = -1, options = null;
    for (let i = 0; i < tail.length; i++) {
      if (!(remaining & (1 << i))) continue;
      const viable = [];
      let largestHere = 1;
      for (const [bits, residue] of rows[i]) {
        const hit = bits & left;
        const size = count(hit);
        if (size > 1) {
          viable.push([hit,residue]);
          largestHere = Math.max(largestHere,size);
        }
      }
      capacity += largestHere;
      if (!viable.length) {
        remaining ^= (1 << i);
        single |= (1 << i);
      } else if (largestHere > largest || (largestHere === largest && viable.length < options.length)) {
        largest = largestHere; best = i; options = viable;
      }
    }
    if (capacity < n) return null;
    if (best < 0) throw Error("inconsistent capacity");
    remaining ^= 1 << best;
    for (const [hit,residue] of options) {
      const result = cover(left & ~hit, remaining, single);
      if (result) { result[best] = residue; return result; }
    }
    return cover(left, remaining, single | (1 << best));
  }
  const result = cover((1n << BigInt(sites.length)) - 1n, (1 << tail.length) - 1, 0);
  const answer = result && [...residues, ...result];
  if (answer) for (let n = 1; n <= length; n++)
    if (!primes.some((p,i) => n % p === answer[i])) throw Error("invalid returned cover");
  return {length, fixed:residues, eligible:sites.length, nodes, residues:answer};
}

const output = {primes, upper:[], lower:null};
for (let a = 0; a < 2; a++) for (let b = 0; b < 3; b++) for (let c = 0; c < 5; c++) {
  const result = profile(132, [a,b,c]);
  if (result.residues !== null) throw Error("unexpected length-132 cover");
  output.upper.push(result);
}
output.lower = profile(131, [1,2,1]);
if (!output.lower.residues) throw Error("missing length-131 witness");
console.log(JSON.stringify(output, null, 2));
