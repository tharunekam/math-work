import {writeFileSync} from "node:fs";

function isPrime(n) {
  if (n < 2) return false;
  for (let f = 2; f*f <= n; f++) if (n % f === 0) return false;
  return true;
}
const limit = 300;
let residuesTested = 0, rawPairs = 0, hits = 0, compositeModuli = 0, squareParameters = 0;
const sample = [];
for (let T = 1; T <= limit; T++) {
  const m = 5*T-1;
  const divisors = Array.from({length: T}, (_,j) => j+1).filter(v => T%v === 0);
  const forbidden = new Set(divisors.map(v => (m-(5*v)%m)%m));
  if (forbidden.size !== divisors.length) throw Error("colliding divisor classes at " + m);
  if (!isPrime(m)) compositeModuli++;
  if (Number.isInteger(Math.sqrt(T))) squareParameters++;
  for (let n = 0; n < m; n++) {
    let hasWitness = false;
    for (let u = 1; u <= T; u++) {
      rawPairs++;
      if ((u*n+1)%m === 0 && (m+1)%(5*u) === 0) hasWitness = true;
    }
    if (hasWitness !== forbidden.has(n)) throw Error("fixed-divisor equivalence failed");
    residuesTested++;
    if (hasWitness) hits++;
  }
  if ([1,4,9,16,30,64,120,144,256,300].includes(T)) {
    sample.push({m,T,divisors:divisors.length,freeClasses:m-forbidden.size});
  }
}
const result = {limit, residuesTested, rawPairs, hits, compositeModuli, squareParameters, sample};
writeFileSync(process.argv[2], JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result));
