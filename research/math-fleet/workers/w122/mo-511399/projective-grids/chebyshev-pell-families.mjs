import {pathToFileURL} from 'node:url';

export const families = [
  {name: 'four-plus', a: 4, D: 13, unit: [649,180], seed: [4,1], den: 12, offset: 4, fixed: [2,3,6]},
  {name: 'four-minus', a: 4, D: 13, unit: [649,180], seed: [4,-1], den: 12, offset: 4, fixed: [2,3,6]},
  {name: 'eight', a: 8, D: 33, unit: [23,4], seed: [6,1], den: 24, offset: 6, fixed: [3,4,6]},
];

function primeModuli(limit) {
  const composite = new Uint8Array(limit+1);
  const primes = [64];
  for (let p=3; p<=limit; p+=2) {
    if (composite[p]) continue;
    primes.push(p);
    for (let multiple=p*p; multiple<=limit; multiple+=2*p) composite[multiple] = 1;
  }
  return primes;
}

function integerRoot(n) {
  if (n<2n) return n;
  let x = 1n << BigInt((n.toString(2).length+1)>>1);
  for (;;) {
    const next = (x+n/x)>>1n;
    if (next>=x) return x;
    x = next;
  }
}

export function exactPellParameter(family, index) {
  const D = BigInt(family.D);
  function multiply(a,b) {
    return [a[0]*b[0]+D*a[1]*b[1], a[0]*b[1]+a[1]*b[0]];
  }
  let power = family.unit.map(BigInt);
  let value = [1n,0n];
  let exponent = index;
  while (exponent) {
    if (exponent%2) value = multiply(value,power);
    power = multiply(power,power);
    exponent = Math.floor(exponent/2);
  }
  const [t,z] = multiply(family.seed.map(BigInt),value);
  if (t*t-D*z*z !== 3n) throw Error('Pell norm identity');
  if ((t-BigInt(family.offset))%BigInt(family.den)) throw Error('Pell congruence');
  const b = (t-BigInt(family.offset))/BigInt(family.den);
  const c = family.a===4
    ? 144n*b**3n+144n*b*b+45n*b+4n
    : 576n*b**3n+432n*b*b+105n*b+8n;
  const moving = family.a===4
    ? 36n*b*b+36n*b+11n
    : 72n*b*b+54n*b+13n;
  return {abc: [BigInt(family.a),b,c],t,z,moving};
}

export function searchPellInputs(family, parameterLimit, inputLimit) {
  const moduli = primeModuli(257);
  const cache = new Map();
  const states = moduli.map(p => {
    const modulus = family.den*p;
    return {p,modulus,t: (family.seed[0]%modulus+modulus)%modulus,
      z: (family.seed[1]%modulus+modulus)%modulus};
  });
  const squares = new Map(moduli.map(p => {
    const table = new Uint8Array(p);
    for (let x=0; x<p; x++) table[x*x%p] = 1;
    return [p,table];
  }));
  if (family.unit[0]**2-family.D*family.unit[1]**2 !== 1) throw Error('Unit norm');
  if (family.seed[0]**2-family.D*family.seed[1]**2 !== 3) throw Error('Seed norm');

  function table(p,b) {
    const key = p+','+b;
    if (cache.has(key)) return cache.get(key);
    const c = (family.a===4
      ? ((144*b+144)%p*b+45)%p*b+4
      : ((576*b+432)%p*b+105)%p*b+8)%p;
    const allowed = new Uint8Array(p);
    let count = 0;
    for (let x=0; x<p; x++) {
      const value = ((1+family.a*x)%p)*((1+b*x)%p)%p*((1+c*x)%p)%p;
      allowed[x] = squares.get(p)[value];
      count += allowed[x];
    }
    const moving = family.a===4 ? ((36*b+36)*b+11)%p : ((72*b+54)*b+13)%p;
    for (const fixed of family.fixed) {
      if (!allowed[fixed%p]) throw Error('Fixed input residue control');
    }
    if (!allowed[moving]) throw Error('Moving input residue control');
    const row = {p,allowed,ratio: count/p};
    cache.set(key,row);
    return row;
  }

  const candidates = [];
  const hits = [];
  let residueTests = 0;
  let knownMovingCandidates = 0;
  for (let index=1; index<=parameterLimit; index++) {
    const rows = [];
    for (const state of states) {
      const {p,t,z,modulus} = state;
      const [u,v] = family.unit;
      state.t = (u*t+family.D*v*z)%modulus;
      state.z = (v*t+u*z)%modulus;
      if (((state.t*state.t-family.D*state.z*state.z-3)%modulus+modulus)%modulus) {
        throw Error('Modular Pell norm');
      }
      const b = (state.t-family.offset)/family.den;
      if (!Number.isInteger(b) || b<0) throw Error('Modular Pell congruence');
      rows.push(table(p,b));
    }
    rows.sort((a,b) => a.ratio-b.ratio);
    let exact = null;
    for (let x=1; x<=inputLimit; x++) {
      if (family.fixed.includes(x)) continue;
      let valid = true;
      for (const row of rows) {
        residueTests++;
        if (!row.allowed[x%row.p]) {
          valid = false;
          break;
        }
      }
      if (!valid) continue;
      exact ??= exactPellParameter(family,index);
      if (BigInt(x)===exact.moving) {
        knownMovingCandidates++;
        continue;
      }
      candidates.push([index,x]);
      const value = exact.abc.reduce((product,a) => product*(1n+a*BigInt(x)),1n);
      const root = integerRoot(value);
      if (root*root===value) {
        hits.push({index,x,abc: exact.abc.map(String),y: String(root),moving: String(exact.moving)});
      }
    }
  }
  return {family: family.name,parameterLimit,inputLimit,moduli,candidates,hits,
    residueTests,knownMovingCandidates,cachedTables: cache.size,markControls: 4*cache.size};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [parameterLimit=2000,inputLimit=8192] = process.argv.slice(2).map(Number);
  if (![parameterLimit,inputLimit].every(n => Number.isSafeInteger(n) && n>=0)) {
    throw Error('Nonnegative integer limits required');
  }
  console.log(JSON.stringify(families.map(family => searchPellInputs(family,parameterLimit,inputLimit))));
}
