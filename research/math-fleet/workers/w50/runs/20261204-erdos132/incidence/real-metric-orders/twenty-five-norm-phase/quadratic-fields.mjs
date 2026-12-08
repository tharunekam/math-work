// Enumerate pairs of imaginary quadratic discriminants in increasing absolute value.
// The primary sieve instead enumerates divisors of each positive discriminant.


const limit = 10000;
function squarefree(n) {
  for (let p = 2; p * p <= n; p++) {
    if (n % (p * p) === 0) return false;
  }
  return true;
}
function gcd(a, b) {
  return b === 0 ? a : gcd(b, a % b);
}
function character(d, p) {
  const residue = ((d % (p === 2 ? 8 : p)) + (p === 2 ? 8 : p)) % (p === 2 ? 8 : p);
  if (d % p === 0) return 0;
  if (p === 2) return residue === 1 || residue === 7 ? 1 : -1;
  if (p === 5) return residue === 1 || residue === 4 ? 1 : -1;
  return residue === 1 ? 1 : -1;
}
function inertAtDegreeOnePrime(d, e, p) {
  const symbols = [character(d, p), character(e, p)];
  return symbols.includes(-1) && !symbols.includes(1);
}

const negative = [];
for (let t = 1; t <= 4 * limit; t++) {
  const odd = t % 4 === 3 && squarefree(t);
  const even = t % 4 === 0 && [2, 3].includes((4 - (t / 4) % 4) % 4) && squarefree(t / 4);
  if (odd || even) negative.push(-t);
}
let pairs = 0;
const hasCandidate = new Set();
const survives = new Set(), survivesSeventeen = new Set();
let baselineSurvivingPairs=0,stillSurvivingPairs=0;
const eliminatedPairs=[];
for (let i = 0; i < negative.length && negative[i] ** 2 <= 4 * limit; i++) {
  const d = negative[i];
  for (let j = i; j < negative.length && d * negative[j] <= 4 * limit; j++) {
    const e = negative[j];
    if (gcd(-d, -e) !== 1) continue;
    const discriminant = d * e;
    const m = discriminant % 4 === 0 ? discriminant / 4 : discriminant;
    if (m < 2 || m > limit) continue;
    pairs++;
    hasCandidate.add(m);
    if (!inertAtDegreeOnePrime(d,e,2) && !inertAtDegreeOnePrime(d,e,3)) {
      baselineSurvivingPairs++;survives.add(m);
      if(d !== -3 && e !== -3 && inertAtDegreeOnePrime(d,e,5)) eliminatedPairs.push({m,d,e});
      else {survivesSeventeen.add(m);stillSurvivingPairs++;}
    }
  }
}
let fields = 0;
for (let m = 2; m <= limit; m++) if (squarefree(m)) fields++;
const newlyCovered = [...survives].filter(m=>!survivesSeventeen.has(m)).sort((a,b)=>a-b);
const result={limit,fields,pairs,baseline_all_sizes:fields-survives.size,baselineSurvivingPairs,five_adic_excluded_pairs:eliminatedPairs.length,stillSurvivingPairs,newly_covered_through_seventeen:newlyCovered.length,total_fields_through_seventeen:fields-survivesSeventeen.size,newly_covered_below_101:newlyCovered.filter(m=>m<=100),remaining_below_101:[...survivesSeventeen].filter(m=>m<=100).sort((a,b)=>a-b),first_field:eliminatedPairs.filter(r=>r.m===14)};
if(fields!==6082||pairs!==9520||fields-survives.size!==3746)throw Error('baseline regression');
console.log(JSON.stringify(result,null,2));