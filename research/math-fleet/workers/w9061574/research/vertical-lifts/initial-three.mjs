import { readFileSync } from 'node:fs';

function initialLayers(input, degrees, base, compact, second, fifth, third) {
  function check(ok, why) { if (!ok) throw Error(why); }
  function mod(x, m) { return (x % m + m) % m; }
  function inverse(x, m) {
    let a = mod(x, m), b = m, u = 1n, v = 0n;
    while (b) {
      const q = a / b;
      [a, b] = [b, a % b];
      [u, v] = [v, u - q * v];
    }
    check(a === 1n, "CRT or exponent inverse failed");
    return mod(u, m);
  }
  function power(x, e, m) {
    if (e < 0n) return power(inverse(x, m), -e, m);
    let r = 1n;
    for (x = mod(x, m); e; e /= 2n) {
      if (e % 2n) r = r * x % m;
      x = x * x % m;
    }
    return r;
  }
  function append(crt, residue, d) {
    const [x, m] = crt;
    return [x + m * mod((residue - x) * inverse(m, d), d), m * d];
  }
  const L = input === null ? 1n : input;
  check(L >= 0n && base.firstVertical === 50 && base.secondVertical === 49 &&
    base.offset === -1, "incorrect adjacent template");
  const degree = degrees.reduce((a, q) => a*q, 1n), shift = 49n - L;
  check(degrees.length > 0 && degrees.every(q => q > 1n && q % 2n === 1n), "invalid lifting degrees");
  const H = BigInt(base.rootModulus) / 6n, y = BigInt(base.root);
  const old = [5,7,37,1297,17,98801,43,31,13,97,19,2467,46441,73,541,
    11,61,101,181,241,311,1171,1201,6781,23,47].map(BigInt);
  const direct = rows => rows.filter(r => r[0] === "direct").map(r => BigInt(r[3]));
  const blocks = [...old, ...fifth.newClasses.map(r => BigInt(r[2])),
    ...direct(compact), ...direct(second)];
  check(blocks.reduce((a, d) => a * d, 1n) === H, "adjacent modulus factorization");
  const target = power(6n, shift, H) * power(y, 7n, H) % H;
  // On the initial layer the row [0 mod 2,3] requires m = -1 mod 3.
  let multiplier = append([target, H], input === null ? 5n : 1n, 6n);
  const fresh = [];
  function rowCheck(m, l, b, e, d) {
    check(d > 1n && power(2n, e, d) === 1n, "false class period");
    check((m % d * power(2n, mod(b, e), d) % d * power(3n, l, d) + 1n) % d === 0n,
      "divisor failed at l=" + l + ", modulus=" + d);
  }
  if (input === null) {
    const period = 1632, hit = new Uint8Array(period);
    for (const [kind, a, e, s] of third) {
      check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && e > 0 &&
        a >= 0 && a < e && period % e === 0, "initial exponent class");
      for (let j = a; j < period; j += e) hit[j] = 1;
      const d = BigInt(s), b = mod(BigInt(a) - shift, BigInt(e));
      if (kind === "new") {
        multiplier = append(multiplier, -inverse(power(2n, b, d), d), d);
        fresh.push(d);
      } else check(kind === "old" && (d === 3n || H % d === 0n), "old divisor");
    }
    check(hit.every(Boolean), "initial layer has a hole");
  }
  const [m, Q] = multiplier;
  for (const [, a, e, s] of compact)
    rowCheck(m, L+1n, BigInt(a+1)-shift, BigInt(e), BigInt(s));
  for (const [, a, e, s] of second)
    rowCheck(m, L, BigInt(a+1)-shift, BigInt(e), BigInt(s));
  if (input === null) for (const [, a, e, s] of third)
    rowCheck(m, 0n, BigInt(a)-shift, BigInt(e), BigInt(s));
  let root = [mod(m, 6n), 6n];
  for (const d of [...blocks, ...fresh]) {
    let u = d - 1n;
    for (const q of degrees) while (u % q === 0n) u /= q;
    if (H % d === 0n) {
      // These two checks justify arbitrary signed shifts on every original block.
      check(power(6n, u, d) === 1n && power(y, 7n*u, d) === 1n, "uniform local lift");
    }
    check(power(m, u, d) === 1n, "multiplier period");
    root = append(root, power(m, inverse(degree, u), d), d);
  }
  const [n, product] = root;
  check(product === Q && n > 1n && n % 2n === 1n && n % 3n !== 0n &&
    power(n, degree, Q) === m, "final root did not replay");
  check([...blocks, ...fresh, 3n].every(d => n > d), "divisor is not proper");
  return {degree: String(degree), gridDegrees: degrees.map(String), adjacentLayers: [String(L),String(L+1n)],
    initialLayer: input === null, initialPeriod: input === null ? 1632 : null,
    initialClasses: input === null ? third.length : 0, freshInitialClasses: fresh.length,
    adjacentClasses: [second.length,compact.length], crtBlocksIncludingSix: 1+blocks.length+fresh.length,
    root: String(n), modulus: String(Q)};
}

const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const args = process.argv.slice(2);
if (args.length > 1 || args.some(a => !/^\d+$/.test(a)))
  throw Error('usage: node initial-three.mjs [FIRST_ADJACENT_LAYER]');
const degrees = [127n,139n,163n,191n,223n];
console.log(JSON.stringify(initialLayers(args.length ? BigInt(args[0]) : null, degrees,
  read('./adjacent-receipt.json').minus, read('./compact-classes.json'),
  read('./adjacent-rows.json').minus, read('../hybrid-fibers/fifth-diagonal.json'),
  read('./initial-three-classes.json')),null,2));
