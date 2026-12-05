// Prime-field binary polynomials are encoded by bit masks; all field operations are exact.
function primeDivisors(n) {
  const primes = [];
  for (let p = 2; p*p <= n; ++p) {
    if (n % p !== 0) continue;
    primes.push(p);
    while (n % p === 0) n /= p;
  }
  if (n > 1) primes.push(n);
  return primes;
}
function check({q, degree, modulusHex}) {
  const M = q**3 - 1, primes = primeDivisors(M);
  const top = 1n << BigInt(degree), modulus = BigInt('0x' + modulusHex);
  function mul(a, b) {
    let value = 0n;
    while (b) {
      if (b & 1n) value ^= a;
      b >>= 1n; a <<= 1n;
      if (a & top) a ^= modulus;
    }
    return value;
  }
  function power(a, n) {
    let value = 1n;
    while (n > 0) {
      if (n % 2) value = mul(value, a);
      a = mul(a,a); n = Math.floor(n/2);
    }
    return value;
  }
  const primitive = a => power(a,M) === 1n && primes.every(p => power(a,M/p) !== 1n);
  // An element of order M exhausts all nonzero residues of the quotient ring, certifying a field.
  if (!primitive(2n)) throw Error('binary polynomial failed primitive check');
  const index = q*q+q+1, e = power(2n,index/3), baseGenerator = power(2n,index);
  for (let i = 0, s = 1n; i < q-1; ++i, s = mul(s,baseGenerator)) {
    const y = mul(s,e), x = 1n ^ y;
    if (!primitive(x)) continue;
    const inverseY = power(y,M-1), anchors = [0];
    for (let b=1; b < M; b *= 4) {
      const parameter = mul(power(x,b)^1n,inverseY);
      if (power(parameter,q) !== parameter) throw Error('point off the affine line');
      anchors.push(b);
    }
    return {q, M, degree, modulusHex, primeDivisors:primes, sIndex:i, xHex:x.toString(16), anchors};
  }
  throw Error('missing primitive point in chosen finite test');
}
const cases = [
  {q:4,degree:6,modulusHex:'43'}, {q:16,degree:12,modulusHex:'1053'},
  {q:64,degree:18,modulusHex:'40027'}, {q:256,degree:24,modulusHex:'100001b'},
];
console.log(JSON.stringify({command:'node verify_anchored_bose_powers.mjs',cases:cases.map(check)},null,2));
