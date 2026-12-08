// Compare three independently counted objects at every strict cutoff through the limit.
const limit = 1000000;
const composite = new Uint8Array(limit + 1);
const primes = [];
for (let p = 2; p <= limit; p++) {
  if (composite[p]) continue;
  primes.push(p);
  if (p <= Math.floor(limit / p)) {
    for (let k = p * p; k <= limit; k += p) composite[k] = 1;
  }
}
function shortSums(seq) {
  const hist = new Uint32Array(limit + 1);
  for (let i = 0; i < seq.length; i++) {
    let sum = 0;
    for (let j = i; j < seq.length; j++) {
      sum += seq[j];
      if (sum >= limit) break;
      hist[sum]++;
    }
  }
  return hist;
}
const all = shortSums(primes);
const odd = shortSums(primes.slice(1));
const startsWithTwo = new Uint8Array(limit + 1);
let prefix = 0;
for (const p of primes) {
  prefix += p;
  if (prefix >= limit) break;
  startsWithTwo[prefix] = 1;
}
let fullCount = 0, oddCount = 0, prefixCount = 0;
const checks = [];
for (let x = 0; x <= limit; x++) {
  if (x > 0) {
    fullCount += all[x-1];
    oddCount += odd[x-1];
    prefixCount += startsWithTwo[x-1];
  }
  if (fullCount !== oddCount + prefixCount) throw Error("prefix identity failed at " + x);
  if (x === 0 || x === 1 || x % 100000 === 0) checks.push({x, fullCount, oddCount, prefixCount});
}
const receipt = {limit, checked:limit+1, primes:primes.length, checks};
console.log(JSON.stringify(receipt, null, 2));
