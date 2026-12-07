// Run with Node.js 18 or later. All counts use integer arithmetic.
const extras = process.argv.includes("--p47") ? [23,47] : process.argv.includes("--p23") ? [23] : [];
const expanded = extras.length > 0 || process.argv.includes("--fourth");
const residue = expanded ? 6624304891442473520361023103181260045804081973340170543n : 1051009078428736115045390774100643n;
const primes = [5, 7, 37, 1297, 17, 98801, 43, 31, 13, 97, 19, 2467, 46441, 73, 541];
if (expanded) primes.push(11,61,101,181,241,311,1171,1201,6781);
primes.push(...extras);

function check(condition, detail) {
  if (!condition) throw Error(detail);
}
function mod(x, n) {
  return (x % n + n) % n;
}
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
function lcm(a, b) {
  return a * (b / gcd(a, b));
}
function inverse(a, n) {
  if (n === 1n) return 0n;
  let x = mod(a, n), y = n, s = 1n, t = 0n;
  while (y) {
    const q = x / y;
    [x, y] = [y, x - q * y];
    [s, t] = [t, s - q * t];
  }
  check(x === 1n, "noninvertible residue");
  return mod(s, n);
}
function fraction(n, d) {
  const g = gcd(n, d);
  return { numerator: String(n/g), denominator: String(d/g), fraction: String(n/g) + "/" + String(d/g), proportion: Number(n)/Number(d) };
}

// The first element of order p-1 gives an exhaustive logarithm table.
// Every multiplication below has integer inputs and product less than 10^10.
function primeFiber(prime) {
  for (let f = 2; f*f <= prime; ++f) check(prime % f !== 0, "nonprime modulus");
  const p = BigInt(prime);
  const multiplier = extras.includes(prime) ? p-1n : residue;
  const target = Number(mod(-inverse(multiplier, p), p));
  for (let g = 2; g < prime; ++g) {
    const log = new Int32Array(prime);
    let x = 1, ord = 0;
    do {
      log[x] = ord++;
      x = x*g % prime;
    } while (x !== 1);
    if (ord !== prime - 1) continue;
    const a = BigInt(log[2]), b = BigInt(log[3]), c = BigInt(log[target]);
    const d = gcd(gcd(a, b), BigInt(ord));
    check(c % d === 0n, "empty prime fiber");
    const base = BigInt(g)**d % p;
    return {prime, generator:g, base, a:a/d, b:b/d, c:c/d, n:BigInt(ord)/d};
  }
  throw Error("primitive root missing");
}

// The affine lattice represents (x+A*s+B*t, y+C*t), for arbitrary integer s,t.
const plane = {x:0n, y:0n, A:1n, B:0n, C:1n};
function intersect({x,y,A,B,C}, {a,b,c,n}) {
  const u = a*A, v = a*B+b*C, h = c-a*x-b*y;
  const d = gcd(u,n), e = gcd(v,d);
  if (h % e) return null;
  const T = d/e, S = n/d;
  const t = mod((h/e)*inverse(v/e,T),T);
  const inv = inverse(u/d,S);
  const s = mod(((h-v*t)/d)*inv,S);
  const slope = mod((-(v*T)/d)*inv,S);
  return {x:mod(x+A*s+B*t,A*S), y:y+C*t, A:A*S, B:mod(A*slope+B*T,A*S), C:C*T};
}
function applyEvent(lattice, congruences) {
  for (const row of congruences) {
    lattice = intersect(lattice,row);
    if (!lattice) return null;
  }
  return lattice;
}
function unionDensity(events) {
  const period = events.flat().reduce((t,row) => lcm(t,row.n),1n);
  const area = period*period;
  let units = 0n, compatibleSubsets = 0;
  function visit(start, lattice, sign) {
    for (let j = start; j < events.length; ++j) {
      const next = applyEvent(lattice,events[j]);
      if (!next) continue;
      const index = next.A*next.C;
      check(area % index === 0n,"lattice index does not divide area");
      units += sign*(area/index);
      ++compatibleSubsets;
      visit(j+1,next,-sign);
    }
  }
  visit(0,plane,1n);
  return {units,area,period,compatibleSubsets};
}
const fibers = primes.map(primeFiber);
const byPrime = new Map(fibers.map(f => [f.prime, f]));
const seven = [{a:1n,b:0n,c:0n,n:7n},{a:0n,b:1n,c:0n,n:7n}];
function orderTwo(p) {
  const {a,n} = byPrime.get(p);
  return n/gcd(a,n);
}
function lowerPrime(l) {
  return l % 2 === 0 ? 7 : l % 4 === 1 ? 37 : l % 8 === 3 ? 1297 : l % 16 === 7 ? 17 : 98801;
}
function middlePrime(l) {
  return l % 3 === 0 ? 43 : l % 6 === 1 ? 31 : l % 12 === 4 ? 13 : l % 12 === 10 ? 97
    : l % 9 === 2 ? 19 : l % 9 === 5 ? 2467 : l % 18 === 8 ? 46441 : l % 36 === 17 ? 73 : 541;
}
// For each row, generalized CRT gives the intersection density of the allowed
// differences k-l. A nonempty conjunction has period lcm of its moduli.
function rowMasks(middle, seventh) {
  const rowPeriod = (middle ? 144 : 16)*(seventh ? 7 : 1);
  const colPeriod = fibers.reduce((v,f) => lcm(v,orderTwo(f.prime)),seventh ? 28n : 4n);
  let units = 0n;
  for (let l = 0; l < rowPeriod; ++l) {
    const classes = [[-1n,4n],[1n,orderTwo(lowerPrime(l))]];
    if (middle) classes.push([0n,orderTwo(middlePrime(l))]);
    if (seventh && l % 7 === 0) classes.push([0n,7n]);
    for (let mask = 1; mask < 1 << classes.length; ++mask) {
      const selected = classes.filter((_,j) => mask & (1<<j));
      if (selected.some(([a,n]) => selected.some(([b,m]) => (a-b) % gcd(n,m)))) continue;
      const period = selected.reduce((v,[,n]) => lcm(v,n),1n);
      units += (selected.length % 2 ? 1n : -1n)*(colPeriod/period);
    }
    // Verify each chosen infinite row family lies in its named prime fiber
    // at both periods of its rectangular generators.
    for (const [p,shift,T] of [[5,-1,4],[lowerPrime(l),1,16],...(middle ? [[middlePrime(l),0,36]] : [])]) {
      const {a,b,c,n} = byPrime.get(p);
      check(mod((a+b)*BigInt(l)+a*BigInt(shift)-c,n) === 0n,"row misses prime fiber");
      check(mod((a+b)*BigInt(T),n) === 0n && mod(a*orderTwo(p),n) === 0n, "missing row period");
    }
  }
  return fraction(units,BigInt(rowPeriod)*colPeriod);
}
// Exhaustive independent check of lattice intersection and inclusion-exclusion
// on all subfamilies of six small-period events, including one rank-two event.
function checkSmall() {
  const events = [5,7,31,13,19].map(p => [byPrime.get(p)]).concat([seven]);
  const per = events.flat().reduce((v,f) => lcm(v,f.n),1n);
  const period = Number(per);
  const signatures = new Array(1<<events.length).fill(0n);
  const numeric = events.map(rs => rs.map(({a,b,c,n}) => [a,b,c,n].map(Number)));
  for (let k = 0; k < period; ++k) for (let l = 0; l < period; ++l) {
    let mask = 0;
    for (let j = 0; j < numeric.length; ++j)
      if (numeric[j].every(([a,b,c,n]) => (a*k+b*l-c)%n === 0)) mask |= 1<<j;
    ++signatures[mask];
  }
  for (let m = 1; m < signatures.length; ++m) {
    const indexes = events.filter((_,j) => m & (1<<j));
    const exact = unionDensity(indexes);
    const enumeration = signatures.reduce((v,count,j) => m&j ? v+count : v,0n);
    check(exact.units*per*per === enumeration*exact.area, "small-family union mismatch");
    const both = indexes.reduce((lat,ev) => lat && applyEvent(lat,ev),plane);
    const intersection = signatures.reduce((v,count,j) => (m&j)===m ? v+count : v,0n);
    check(both ? intersection*both.A*both.C===per*per : intersection===0n,"small-family intersection mismatch");
  }
}
checkSmall();
const output = {extraMinusOnePhases:extras,primeFibers:fibers.map(f=>({...f,orderTwo:orderTwo(f.prime)})),selectedLowerQuarter:rowMasks(false,false),
  selectedAll:rowMasks(true,false),selectedWithSeven:rowMasks(true,true)};
for (const [label,events] of [["completeFibers",fibers.map(f=>[f])],["completeWithSeven",fibers.map(f=>[f]).concat([seven])]]) {
  const {units,area,period,compatibleSubsets} = unionDensity(events);
  output[label] = {period, compatibleSubsets, ...fraction(units,area), complement:fraction(area-units,area)};
}
console.log(JSON.stringify(output,(_,v)=>typeof v==="bigint" ? String(v) : v,2));
