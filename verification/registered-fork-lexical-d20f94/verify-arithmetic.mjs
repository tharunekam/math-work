import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

// Verify W9061625's finite certificate using independently computed partition counts.
function verify(source) {
  const ensure = (condition, message) => { if (!condition) throw Error(message) };
  const cutoff = 1000;
  const p = Array(cutoff + 1).fill(0n), q = Array(cutoff + 1).fill(0n);
  p[0] = 1n;
  q[0] = 1n;
  for (let part = 1; part <= cutoff; part++) {
    for (let n = part; n <= cutoff; n++) p[n] += p[n - part];
    for (let n = cutoff; n >= part; n--) q[n] += q[n - part];
  }
  for (const [name, values] of [['pValue', p], ['qValue', q]]) {
    const match = source.match(new RegExp('def ' + name + ' [^\\n]*?digit 112 (0x[\\da-fA-F]+)'));
    ensure(match, 'Missing packed coefficients for ' + name);
    let packed = BigInt(match[1]);
    const mask = (1n << 112n) - 1n;
    for (let n = 0; n <= cutoff; n++, packed >>= 112n)
      ensure((packed & mask) === values[n], `${name} coefficient ${n}`);
    ensure(packed === 0n, 'Trailing partition coefficients');
  }
  function blocks(name, width, count) {
    const regex = new RegExp('private def ' + name + 'Block(\\d+) : Array Nat := #\\[([^\\]]*)\\]', 'g');
    const values = [];
    for (const row of source.matchAll(regex)) {
      ensure(Number(row[1]) * width === values.length, 'Bad block offset ' + row[1]);
      values.push(...row[2].split(',').map(token => BigInt(token.trim())));
    }
    ensure(values.length === count, 'Unexpected record count ' + name);
    return values;
  }
  function reader(z) {
    return {
      empty: () => z === 0n,
      next() {
        let value = 0n;
        for (let offset = 0n; offset < 48n * 7n; offset += 7n) {
          const byte = z & 255n;
          z >>= 8n;
          value |= (byte & 127n) << offset;
          if (byte < 128n) return value;
        }
        throw Error('Oversized varint');
      }
    };
  }
  function pow(base, exponent, modulus) {
    let result = 1n;
    while (exponent > 0n) {
      if (exponent & 1n) result = result * base % modulus;
      base = base * base % modulus;
      exponent >>= 1n;
    }
    return result;
  }
  function gcd(a, b) { while (b) [a, b] = [b, a % b]; return a }
  const primes = [];
  function factors(stream) {
    const result = [];
    while (!stream.empty()) {
      const tag = stream.next() - 1n;
      ensure(tag >= 0n && result.length < 32, 'Bad factor tag');
      const index = Number(tag >> 1n), exponent = tag & 1n ? stream.next() : 1n;
      ensure(index < primes.length && exponent > 0n, 'Bad prime dependency');
      result.push([primes[index], exponent]);
    }
    return result;
  }
  const product = fs => fs.reduce((acc, [value, exponent]) => acc * value ** exponent, 1n);
  let minusOrderTests = 0, plusOrderTests = 0;
  for (const code of blocks('ordinary', 64, 10908)) {
    const stream = reader(code), N = stream.next(), a = stream.next(), fs = factors(stream);
    if (N !== 2n) {
      ensure(N > 2n && product(fs) === N - 1n && pow(a, N - 1n, N) === 1n, 'Scalar Lucas return');
      for (const [prime] of fs) {
        ensure(pow(a, (N - 1n) / prime, N) !== 1n, 'Scalar Lucas order');
        minusOrderTests++;
      }
    }
    primes.push(N);
  }
  function quadPow(N, D, base, exponent) {
    const mul = ([a, b], [c, d]) => [(a*c + D*b*d) % N, (a*d + b*c) % N];
    let result = [1n, 0n];
    while (exponent > 0n) {
      if (exponent & 1n) result = mul(result, base);
      base = mul(base, base);
      exponent >>= 1n;
    }
    return result;
  }
  const codes = blocks('witness', 32, cutoff + 1);
  let scalar = 0, quadratic = 0, largest = 0n, largestAt = 0, maxK = 0;
  for (let n = 2; n <= cutoff; n++) {
    const stream = reader(codes[n]), k = stream.next(), tag = stream.next(), D = stream.next(), v = stream.next();
    const fs = factors(stream), N = k * p[n] * q[n] * (p[n] - q[n]) - 1n;
    ensure(k >= 1n && k <= BigInt(n), 'Witness out of range at ' + n);
    if (tag) {
      ensure(primes[Number(tag - 1n)] === N, 'Wrong scalar witness ' + n);
      scalar++;
    } else {
      ensure(N > 1n && product(fs) === N + 1n, 'Quadratic factorization ' + n);
      const h = ((v*v) % N + N - D % N) % N, inv = pow(h, N - 2n, N);
      const g = [(v*v + D)*inv % N, 2n*v*inv % N], [x,y] = quadPow(N,D,g,N+1n);
      ensure(x === 1n && y === 0n, 'Quadratic return ' + n);
      for (const [prime] of fs) {
        const [u,w] = quadPow(N,D,g,(N+1n)/prime);
        ensure(gcd(N, gcd(u + N - 1n, w)) === 1n, 'Quadratic order ' + n);
        plusOrderTests++;
      }
      quadratic++;
    }
    if (N > largest) { largest = N; largestAt = n }
    maxK = Math.max(maxK, Number(k));
  }
  return {cutoff, partition_coefficients_checked:2*(cutoff+1), certified_scalar_rows:primes.length, scalar_factor_order_checks:minusOrderTests,
    checked_targets:scalar+quadratic, target_scalar:scalar, target_quadratic:quadratic, quadratic_factor_order_checks:plusOrderTests,
    maximum_k:maxK, largest_target_n:largestAt, largest_target_prime:largest.toString(), largest_target_bits:largest.toString(2).length};
}

const bytes = readFileSync(process.argv[2]);
const sha256 = createHash('sha256').update(bytes).digest('hex');
if (sha256 !== '792d709364805aa02adcdcd6ac43d7e6c19c312621d31a4c97e3f473ee4a5f26') throw Error('Unexpected source bytes');
console.log(JSON.stringify(verify(bytes.toString('utf8')), null, 2));
