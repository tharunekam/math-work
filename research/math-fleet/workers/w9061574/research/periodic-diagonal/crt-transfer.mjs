import { readFileSync } from "node:fs";

function gcd(x, y) {
  while (y !== 0n) [x, y] = [y, x % y];
  return x;
}

function power(x, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent % 2n === 1n) result = result * x % modulus;
    x = x * x % modulus;
    exponent /= 2n;
  }
  return result;
}

function primePowers(value) {
  const result = new Map();
  for (let p = 2; p*p <= value; ++p) {
    if (value % p !== 0) continue;
    let q = 1;
    while (value % p === 0) {
      q *= p;
      value /= p;
    }
    result.set(p,q);
  }
  if (value > 1) result.set(value,value);
  return result;
}

function trialFactors(modulus, bound) {
  const composite = new Uint8Array(bound+1);
  const divisors = [];
  let cofactor = modulus;
  for (let p = 2; p <= bound; ++p) {
    if (composite[p]) continue;
    for (let j = p*p; j <= bound; j += p) composite[j] = 1;
    if (cofactor % BigInt(p) !== 0n) continue;
    divisors.push(p);
    while (cofactor % BigInt(p) === 0n) cofactor /= BigInt(p);
  }
  return {divisors,cofactor};
}

// Construct a cyclic character by primitive roots and baby-step/giant-step.
// Each of the three discrete logarithms is checked by modular exponentiation.
function primeCharacter(p, multiplier) {
  const prime = BigInt(p);
  if (multiplier % prime === 0n) return null;
  const order = prime-1n;
  const divisors = [...primePowers(p-1).keys()].map(BigInt);
  let generator = 2n;
  while (!divisors.every(d => power(generator,order/d,prime) !== 1n)) ++generator;
  const length = Math.ceil(Math.sqrt(p-1));
  const baby = new Map();
  let x = 1n;
  for (let j = 0; j < length; ++j) {
    baby.set(x,BigInt(j));
    x = x*generator % prime;
  }
  const giant = power(generator,order-BigInt(length),prime);
  function logarithm(target) {
    let x = target;
    for (let i = 0; i <= length; ++i) {
      if (baby.has(x)) {
        const z = (BigInt(i*length)+baby.get(x)) % order;
        if (power(generator,z,prime) !== target) throw Error("discrete logarithm mismatch");
        return z;
      }
      x = x*giant % prime;
    }
    throw Error("incomplete primitive-root orbit");
  }
  const target = prime-power(multiplier%prime,prime-2n,prime);
  const a = logarithm(2n), b = logarithm(3n), c = logarithm(target);
  const d = gcd(gcd(a,b),order);
  if (c % d !== 0n) return null;
  return {p, a:a/d, b:b/d, c:c/d, n:order/d};
}

function fraction(n,d) {
  const common = gcd(n,d);
  return {numerator:n/common,denominator:d/common};
}

function localSignatures(events, Q) {
  const relevant = [];
  let free = 0n;
  for (const [index,event] of events.entries()) {
    const rows = [];
    for (const r of event) {
      const g = gcd(BigInt(Q),r.n);
      if (g>1n) rows.push({a:Number(r.a%g),b:Number(r.b%g),c:Number(r.c%g),q:Number(g)});
    }
    const bit = 1n << BigInt(index);
    if (rows.length) relevant.push({bit,rows});
    else free |= bit;
  }
  const weights = new Map();
  const area = BigInt(Q)**2n;
  if (relevant.length===1 && relevant[0].rows.length===1) {
    const {bit,rows:[r]} = relevant[0];
    const g = gcd(gcd(BigInt(r.a),BigInt(r.b)),BigInt(r.q));
    const hits = BigInt(r.c)%g ? 0n : area*g/BigInt(r.q);
    weights.set(free|bit,hits);
    weights.set(free,area-hits);
  } else {
    if (!Number.isSafeInteger(2*Q*Q)) throw Error("local arithmetic exceeds exact integer precision");
    for (let k = 0; k < Q; ++k) for (let l = 0; l < Q; ++l) {
      let mask = free;
      for (const {bit,rows} of relevant) {
        if (rows.every(r => (r.a*k+r.b*l-r.c)%r.q === 0)) mask |= bit;
      }
      weights.set(mask,(weights.get(mask) ?? 0n)+1n);
    }
  }
  if ([...weights.values()].reduce((a,b)=>a+b,0n) !== area) throw Error("local mass mismatch");
  return weights;
}

// A bit survives precisely while every processed local condition holds.
// Finished events cover the full fiber over the unprocessed prime powers.
function transfer(events) {
  const powers = new Map();
  for (const event of events) for (const r of event) {
    for (const [p,Q] of primePowers(Number(r.n))) powers.set(p,Math.max(Q,powers.get(p) ?? 1));
  }
  let period = 1n;
  let states = new Map([[(1n<<BigInt(events.length))-1n,1n]]);
  const profile = [];
  for (const [p,Q] of [...powers].sort(([a],[b])=>a-b)) {
    const signatures = localSignatures(events,Q);
    period *= BigInt(Q);
    let finished = 0n;
    for (const [i,event] of events.entries()) {
      if (event.every(r=>period%r.n===0n)) finished |= 1n<<BigInt(i);
    }
    const next = new Map();
    for (const [mask,weight] of states) for (const [local,multiplicity] of signatures) {
      const surviving = mask & local;
      if ((surviving&finished)!==0n || multiplicity===0n) continue;
      next.set(surviving,(next.get(surviving) ?? 0n)+weight*multiplicity);
    }
    profile.push({prime:p,power:Q,localMasks:signatures.size,pendingMasks:next.size});
    states = next;
  }
  if ([...states.keys()].some(mask=>mask!==0n)) throw Error("unfinished event");
  const area = period**2n;
  const misses = states.get(0n) ?? 0n;
  return {period,covered:fraction(area-misses,area),uncovered:fraction(misses,area),profile};
}

const pathname = process.argv[2] ?? new URL("../hybrid-fibers/fifth-diagonal.json",import.meta.url);
const data = JSON.parse(readFileSync(pathname,"utf8"));
const modulus = BigInt(data.modulus), multiplier = BigInt(data.residue);
const bound = Number(process.argv[3] ?? 1000000);
if (!Number.isSafeInteger(bound) || bound<3 || modulus<2n || multiplier<=0n) throw Error("invalid input");
const {divisors,cofactor} = trialFactors(modulus,bound);
const usable = divisors.filter(p=>p>3 && BigInt(p)<=multiplier);
const rows = usable.map(p=>primeCharacter(p,multiplier)).filter(r=>r!==null);
const events = rows.map(r=>[r]);
const report = {primeBound:bound,trialDivisors:divisors,cofactor,characters:rows,ordinary:transfer(events)};
if (data.root !== undefined) {
  const root = BigInt(data.root);
  if (root<2n || root**7n<multiplier || power(root,7n,modulus)!==multiplier%modulus) throw Error("invalid seventh-power root");
  const grid = [{a:1n,b:0n,c:0n,n:7n},{a:0n,b:1n,c:0n,n:7n}];
  report.withSeventhPower = transfer([...events,grid]);
}
console.log(JSON.stringify(report,(_key,x)=>typeof x==="bigint"?String(x):x,2));
