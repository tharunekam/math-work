// Reproduce the marked-prime reciprocal bounds for the 13313/39937 valuation-six branch.
// All interval endpoints, inequalities, and ceiling operations are integer arithmetic.
// A candidate survives if it has no exhibited divisor at most 151. It need not be prime.
"use strict";

const SCALE = 10n ** 15n;
const CUTOFF = 2 ** 26;
const LOWER = 8192;
const FIXED_FLOOR = 16777217;
const LARGE_MARK = 150000;
const SMALLEST_DIVISORS = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
  67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151];

function ceiling(n, d) {
  if (n < 0n || d <= 0n) throw new Error("unexpected nonpositive denominator or negative numerator");
  return (n + d - 1n) / d;
}

function survives(n) {
  if (!Number.isSafeInteger(n) || n < 2) throw new Error("candidate outside the exact integer range");
  for (const p of SMALLEST_DIVISORS) {
    if (p * p > n) return true;
    if (n % p === 0) return n === p;
  }
  return true;
}

function geometricPath(q) {
  const p = BigInt(q);
  return ceiling(SCALE * (2n * p - 1n), p * (p - 1n));
}

function pathMass(q, depth = 4) {
  if (depth === 0) return geometricPath(q);
  let maximum = geometricPath(62 * q - 1);
  for (const factor of [2, 8, 32]) {
    const candidate = factor * q - 1;
    if (survives(candidate)) {
      const bound = pathMass(candidate, depth - 1);
      if (bound > maximum) maximum = bound;
    }
  }
  return ceiling(SCALE, BigInt(q)) + maximum;
}

// All q=2^v*z-1 that lead to possible singleton-root components below the cutoff.
function roots(z, threshold = LOWER) {
  const result = [];
  for (let m = 2 * z; m <= CUTOFF; m *= 2) {
    const q = m - 1;
    if (q >= threshold && q % 3 === 1 && survives(q)) result.push(q);
  }
  return result;
}

function singletonRows() {
  const rows = [];
  for (let z = 8967; z < LARGE_MARK; z++) {
    if (!survives(z)) continue;
    const mass = roots(z).reduce((total, q) => total + pathMass(q), 0n);
    rows.push({primeCandidate: z, mass});
  }
  return rows;
}

function pairBound(rows, numerator, denominator) {
  // Check 1/p+1/q <= numerator/denominator. For fixed p this is a lower bound on q.
  // The suffix array yields the largest individual bound among all admissible q.
  const suffix = rows.slice();
  for (let i = rows.length - 2; i >= 0; i--) {
    if (suffix[i + 1].mass > suffix[i].mass) suffix[i] = suffix[i + 1];
  }
  let best = {mass: 0n, pair: []};
  for (let i = 0; i < rows.length; i++) {
    const p = BigInt(rows[i].primeCandidate);
    const remainder = numerator * p - denominator;
    if (remainder <= 0n) continue;
    const minimumQ = ceiling(denominator * p, remainder);
    let lo = i + 1, hi = rows.length;
    while (lo < hi) {
      const mid = Math.floor((lo + hi) / 2);
      if (BigInt(rows[mid].primeCandidate) < minimumQ) lo = mid + 1;
      else hi = mid;
    }
    if (lo < rows.length) {
      const mass = rows[i].mass + suffix[lo].mass;
      if (mass > best.mass) best = {mass, pair: [rows[i].primeCandidate, suffix[lo].primeCandidate]};
    }
  }
  return best;
}

function fraction(n, d = 1n) {
  n = BigInt(n); d = BigInt(d);
  if (d <= 0n || n < 0n) throw new Error("invalid nonnegative fraction");
  return {n, d};
}
function plus(a, b) { return fraction(a.n*b.d + b.n*a.d, a.d*b.d); }
function minus(a, b) { return fraction(a.n*b.d - b.n*a.d, a.d*b.d); }
function times(a, b) { return fraction(a.n*b.n, a.d*b.d); }
function divide(a, b) { return fraction(a.n*b.d, a.d*b.n); }
function scaleUp(a) { return ceiling(SCALE*a.n, a.d); }
function reciprocals(ps) { return ps.reduce((s,p) => plus(s, fraction(1,p)), fraction(0)); }
const ONE = fraction(1);

function knownRoots(tops, marks, threshold, floor) {
  const pure = [...new Set([1, ...marks].flatMap(m => roots(m, threshold)))];
  const charged = new Map(tops.map(p => [p, new Set()]));
  for (let mask = 1; mask < 2 ** tops.length; mask++) {
    const selected = tops.filter((_, i) => mask & (2 ** i));
    const product = selected.reduce((a,b) => a*b, 1);
    if (product * 2 > CUTOFF) continue;
    for (const m of [1,...marks]) {
      if (product*m*2 > CUTOFF) continue;
      for (const q of roots(product*m, threshold))
        for (const top of selected) charged.get(top).add(q);
    }
  }
  const alpha = fraction(2*threshold-1,threshold-1);
  let total = pure.reduce((acc,q) => acc + pathMass(q), 0n);
  for (const top of tops) {
    let maximum = scaleUp(divide(alpha,fraction(Math.min(CUTOFF,2*top*floor-1))));
    for (const q of charged.get(top)) {
      const value = pathMass(q);
      if (value>maximum) maximum=value;
    }
    total+=maximum;
  }
  return total;
}

function baseForRank(k) {
  const floor = k===6 ? 8967 : 11068;
  const marks = [13313,39937], tops = [223,607,3967];
  const u = k===6 ? fraction(373388747,3345141940812) : fraction(36011561,398231183430);
  const s = reciprocals(marks);
  const alpha = fraction(2*LOWER-1,LOWER-1);
  const dyadic = times(times(alpha,fraction(LOWER+1,LOWER)),fraction(2,3));
  const knownProducts = divide(times(s,s),minus(ONE,s));
  const unknownProducts = divide(u,times(minus(minus(ONE,s),u),minus(ONE,s)));
  const tail = plus(plus(knownProducts,minus(unknownProducts,u)),fraction(4,FIXED_FLOOR));
  // Uniform root tails for three known families and at most two singled out extra marks.
  const cutoffTail = times(alpha,plus(fraction(4,CUTOFF),fraction(8,3*CUTOFF)));
  return {base:knownRoots(tops,marks,LOWER,floor)+scaleUp(plus(cutoffTail,times(dyadic,tail))),
    largeMark:scaleUp(divide(dyadic,fraction(LARGE_MARK)))};
}

function survey() {
  const rows = singletonRows();
  const rank7 = rows.filter(r=>r.primeCandidate>=11068);
  const pair = pairBound(rank7,36011561n,398231183430n);
  const maxSingle = rank7.reduce((a,b)=>a.mass>b.mass?a:b);
  const exceptional = rows.filter(r=>r.mass>102000000000n);
  const rank6Base=baseForRank(6), rank7Base=baseForRank(7);
  const rank7Worst=[pair.mass,maxSingle.mass+rank7Base.largeMark,2n*rank7Base.largeMark]
    .reduce((a,b)=>a>b?a:b);
  return {scale:SCALE,threshold:LOWER,upperCutoff:CUTOFF,divisorLimit:151,rowCount:rows.length,
    baseAtSix:rank6Base,baseAtSeven:rank7Base,rank6Exceptions:exceptional,rank7Pair:pair,
    rank7Single:maxSingle,rank7Upper:rank7Base.base+rank7Worst};
}
function power(a,n) { return fraction(a.n**BigInt(n),a.d**BigInt(n)); }
function lowerForPrefix(prefix,marker) {
  const correction=times(times(plus(ONE,fraction(1,2n**64n)),plus(ONE,fraction(1,BigInt(marker)**2n))),
    times([13313,39937].map(p=>plus(ONE,fraction(1,BigInt(p)**6n))).reduce(times),
      power(plus(ONE,fraction(1,BigInt(FIXED_FLOOR)**2n)),3)));
  const ratio=prefix.reduce((s,p)=>times(s,fraction(p+1,p)),fraction(4194304,4196191));
  const lower=minus(ONE,times(correction,ratio));
  return SCALE*lower.n/lower.d;
}
function fixedUpper(tops,marker,T) {
  const marks=[marker,13313,39937];
  const s=reciprocals(marks);
  const u=reciprocals([16777217,1238926361552897,93461639715357977769163558199606896584051237541638188580280321n]);
  const alpha=fraction(2*T-1,T-1);
  const dyadic=times(times(alpha,fraction(T+1,T)),fraction(2,3));
  const smooth=plus(divide(times(s,s),minus(ONE,s)),divide(u,times(minus(minus(ONE,s),u),minus(ONE,s))));
  return knownRoots(tops,marks,T,FIXED_FLOOR)
    +scaleUp(plus(times(alpha,fraction(16,3*CUTOFF)),times(dyadic,smooth)));
}
function possibilities(tips,marker,lo,hi) {
  const candidates=new Set();
  for(let mask=0;mask<2**tips.length;mask++){
    let product=1;
    for(let i=0;i<tips.length;i++)if(mask & 2**i)product*=tips[i];
    if(2*product-1>hi)continue;
    for(const m of [1,marker,13313,39937])for(const q of roots(product*m,lo))if(q<=hi)candidates.add(q);
  }
  return [...candidates].sort((x,y)=>x-y);
}
function fourSteps(){
  const positions=[
    {prefix:[3967],tips:[223,607,3967],next:18637},
    {prefix:[3967,18637],tips:[223,607,3967,18637],next:19423},
    {prefix:[3967,18637,19423],tips:[223,3967,18637,19423],next:37273},
    {prefix:[3967,18637,19423,37273],tips:[223,3967,19423,37273],next:null}];
  return positions.map(({prefix,tips,next})=>{
    const lo=Math.max(8192,prefix.at(-1)+1);
    const hi=next===null?lo-1:next;
    return {prefix,tips,next,candidates:possibilities(tips,9319,lo,hi),upper:fixedUpper(tips,9319,hi+1),lower:lowerForPrefix(prefix,9319)};
  });
}
function extendDivisorScreen(limit) {
  for (let i=SMALLEST_DIVISORS.at(-1)+1; i<=limit; i++) {
    if (SMALLEST_DIVISORS.every(p=>i%p!==0)) SMALLEST_DIVISORS.push(i);
  }
}

function checkExceptionalSix() {
  const marker=10321, limit=2*FIXED_FLOOR-1;
  const survivors=[];
  const stats={nodes:0,exceeded:0,closedByMass:0,aboveCutoff:0};
  function visit(prefix,tips,inverseRatio) {
    stats.nodes++;
    const lower=lowerForPrefix(prefix,marker);
    const lo=Math.max(8192,prefix.at(-1)+1);
    const possible=possibilities(tips,marker,lo,limit-1);
    for (const q of [...possible,limit]) {
      if (fixedUpper(tips,marker,q)<lower) {
        stats.closedByMass++;
        return;
      }
      if(q===limit) {
        stats.aboveCutoff++;
        survivors.push(prefix);
        return;
      }
      const nextRatio=times(inverseRatio,fraction(q+1,q));
      if(nextRatio.n>=nextRatio.d) {
        stats.exceeded++;
        continue;
      }
      const nextTips=[...tips.filter(p=>(q+1)%p!==0),q];
      visit([...prefix,q],nextTips,nextRatio);
    }
  }
  visit([3967],[223,607,3967],times(fraction(4194304,4196191),fraction(3968,3967)));
  const forced=survivors[0].filter(x=>survivors.every(xs=>xs.includes(x)));
  return {stats,forced};
}

const markedSurvey=survey();
extendDivisorScreen(2003);
const excluded9319=fourSteps();
const exceptional10321=checkExceptionalSix();
if (markedSurvey.baseAtSix.base + 102000000000n >= 197000000000n ||
    markedSurvey.rank7Upper >= 197000000000n) throw new Error("global budget check failed");
if (markedSurvey.rank6Exceptions.map(x=>x.primeCandidate).join(",")!=="9319,10321") throw new Error("unexpected rank-six candidates");
for (const row of excluded9319) {
  if (row.upper>=row.lower || row.candidates.join(",")!==(row.next===null?"":String(row.next))) {
    throw new Error("rank-six 9319 check failed");
  }
}
const expected=[3967,19423,20641,41281,79873,82561,82567,126943,131071,155383,165133,330271,524287,852031,1048573,1321063];
if (exceptional10321.forced.join(",")!==expected.join(",")) throw new Error("exceptional prefix mismatch");
const data={markedSurvey,excluded9319,exceptional10321};
console.log(JSON.stringify(data,(_,v)=>typeof v==="bigint"?v.toString():v,2));
