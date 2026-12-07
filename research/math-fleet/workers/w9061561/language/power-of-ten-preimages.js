/*
A087597. Let D read the unsigned differences of adjacent decimal digits as an
ordinary integer, so initial zero differences do not change its value. Write
T(j) = j(j+1)/2. For any triangular m with D(m)=T(10^k), k>=2,
either k=2 (mod L) or L divides 2k, with
L = 171743220341881937312613861363552000.
There are no such m for 2 <= k < L/2, with no bound on the length of m.
This is a computational number theory certificate for a subfamily. The
registered infinitude statement is still open. This file is a JavaScript
replay. It does not assert Lean certification.

For k>=2 the digits of T(10^k) are a 5 followed by k-1 zeros, repeated
twice. A digit has one partner at distance five. Consequently the input
digits must consist of h copies of b, k of its partner c, and k of b,
where h>=1 and b is a nonzero digit. All possible leading zero differences
are accounted for by h. The last two digits are bb, so modulo 25 the
necessary square condition 8m+1=(2i+1)^2 restricts b to 1, 5 or 6.

For each test modulus, the replay constructs powers of 10 and repunits by
appending a single digit, and verifies that the stated period resets both.
It tabulates ALL squares directly. Starting with all residues, it lifts both
exponents h and k, discarding a triple only if a required square is absent.
The periods in the lift table are separate refinements of the same modulus
360. If k=2 mod 360, only residue 2 can survive at each refinement. Otherwise
the surviving residues 0 and period/2 give period | 2k at every refinement.
Taking the lcm gives the bound above.

The k=2 case gives b=5 and 360|h. Writing U=3(2i+1), the digit formula gives
U^2=400000*10^h-396031. For h=360t, the index100 table forces every listed q
to divide t and hence 20654363922192000 to divide h. On the other hand
X=1000*10^(h/3), Y=50U satisfy Y^2=X^3-990077500. For integral solutions,
von Kaenel's Corollary 7.4 gives log X <= log |a| + 4 A (log A)^2 with
a=-990077500 and A=2^8*3^5*product(p^min(2,ord_p(a))). Since |a| is
2500*396031 and gcd(396031,10)=1, A <= 2^8*3^5*4*25*396031. Now log(10)>2,
log |a|<21 and log A<29 force h strictly below the positive divisor above.
This rules out k=2. W125 already excluded that individual output index in
its inverse census. The argument here also checks this endpoint independently.

References:
R. von Kaenel, Integral points on moduli schemes of elliptic curves,
Trans. London Math. Soc. 1 (2014), Cor. 7.4, doi:10.1112/tlms/tlu003.
W125 inverse census:
https://github.com/tharunekam/math-work/tree/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/census/inverse
*/
// Exact finite certificates for decimal triangular preimages of T(10^k).
// Run with Node.js 16 or newer. No external packages are needed.
function verify(certificate) {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  function gcd(a, b) {
    return b === 0n ? a : gcd(b, a % b);
  }
  function lcm(a, b) {
    return a / gcd(a, b) * b;
  }
  function decimalBlocks(period, modulus) {
    // Products below 10 * modulus^2 fit exactly into a JS integer.
    check(modulus > 1 && 10 * modulus ** 2 < Number.MAX_SAFE_INTEGER, "unsafe modulus");
    const power = new Uint32Array(period + 1);
    const ones = new Uint32Array(period + 1);
    power[0] = 1;
    for (let i = 1; i <= period; i++) {
      power[i] = power[i - 1] * 10 % modulus;
      ones[i] = (ones[i - 1] * 10 + 1) % modulus;
    }
    check(power[period] === 1 && ones[period] === 0, "invalid block period");
    const square = new Uint8Array(modulus);
    for (let i = 0; i < modulus; i++) square[i * i % modulus] = 1;
    return { power, ones, square };
  }
  function lift(triples, previous, period, moduli) {
    check(period % previous === 0, "invalid lift");
    let candidates = [];
    for (const [b, k0, h0] of triples) {
      for (let k = k0; k < period; k += previous) {
        for (let h = h0; h < period; h += previous) candidates.push([b, k, h]);
      }
    }
    for (const modulus of moduli) {
      const { power, ones, square } = decimalBlocks(period, modulus);
      candidates = candidates.filter(([b, k, h]) => {
        const c = b < 5 ? b + 5 : b - 5;
        const prefix = (b * ones[h] * power[k] + c * ones[k]) % modulus;
        const value = (prefix * power[k] + b * ones[k]) % modulus;
        return square[(8 * value + 1) % modulus] === 1;
      });
    }
    return candidates;
  }
  const viableDigits = [];
  const squares25 = new Set(Array.from({ length: 25 }, (_, i) => i * i % 25));
  for (let b = 1; b <= 9; b++) {
    if (squares25.has((8 * (11 * b) + 1) % 25)) viableDigits.push(b);
  }
  check(viableDigits.join(",") === "1,5,6", "modulo 25");
  let survivors = viableDigits.map(b => [b, 0, 0]);
  let previous = 1;
  for (const [period, moduli] of certificate.base) {
    survivors = lift(survivors, previous, period, moduli);
    previous = period;
  }
  check(previous === 360 && survivors.length === 11, "base certificate");
  check(survivors.filter(([, k]) => k === 2).length === 1 &&
    survivors.some(([b, k, h]) => b === 5 && k === 2 && h === 0), "base index 100");
  let exponentPeriod = 360n;
  for (const [period, moduli] of certificate.lifts) {
    const rows = lift(survivors, 360, period, moduli);
    check(rows.every(([, k]) => k === 0 || k === 2 || 2 * k === period), "exponent residues");
    check((period / 2) % 360 !== 2, "incompatible distinguished class");
    exponentPeriod = lcm(exponentPeriod, BigInt(period));
  }
  check(exponentPeriod === BigInt(certificate.period), "exponent lcm");
  let prefixPeriod = 1n;
  for (const [q, moduli] of certificate.index100) {
    let candidates = Array.from({length: q}, (_, t) => t);
    for (const modulus of moduli) {
      const { power, square } = decimalBlocks(360 * q, modulus);
      candidates = candidates.filter(t => {
        const a = (400000 * power[360 * t] - 396031) % modulus;
        return square[(a + modulus) % modulus] === 1;
      });
    }
    check(candidates.length === 1 && candidates[0] === 0, "prefix residues");
    prefixPeriod = lcm(prefixPeriod, BigInt(q));
  }
  check(prefixPeriod * 360n === 20654363922192000n, "prefix lcm");
  const conductorBound = 2n ** 8n * 3n ** 5n * 4n * 25n * 396031n;
  check(conductorBound === 2463629644800n, "height constant");
  // ln(10)>2, ln(990077500)<21, ln(conductorBound)<29.
  const twiceHeightBound = 3n * (21n + 4n * conductorBound * 29n ** 2n);
  check(twiceHeightBound < 2n * 360n * prefixPeriod, "height comparison");
  return { baseTriples: survivors.length, exponentPeriod: exponentPeriod.toString(),
    firstPossibleExponentAboveOne: (exponentPeriod / 2n).toString(),
    index100PrefixDivisor: (360n * prefixPeriod).toString() };
}

const certificate = {
  base: [
    [2, [11]],
    [6, [37, 7, 13]],
    [12, [9901, 101]],
    [60, [211, 41, 3541, 2161, 61, 27961, 31, 9091]],
    [120, [137, 73]],
    [360, [3169, 52579, 29611, 181, 98641]],
  ],
  lifts: [
    [4680, [53, 79, 131, 157, 313, 521, 859, 937, 1171, 2341, 3121]],
    [6120, [103, 307, 409, 613, 1021, 1361, 1531, 2857, 3061, 4013, 6121, 8161]],
    [6840, [191, 229, 457, 571, 761, 1901, 2053, 2281, 3041, 4561, 4789, 6841, 13681, 20521]],
    [8280, [47, 139, 277, 461, 691, 829, 1289, 1381, 1657, 2393, 4969, 5521, 16561]],
    [9000, [151, 251, 401, 601, 751, 1201, 1601, 1801, 2251, 3001, 4001, 5051, 9001, 11251, 21751]],
    [9720, [109, 163, 487, 541, 757, 811, 1459, 1621, 3889, 4861, 8101, 9397, 9721, 19441, 58321, 69499]],
    [10440, [59, 233, 349, 523, 1451, 1741, 2089, 3191, 4003, 6961, 13921, 15661, 16763, 38861]],
    [11520, [17, 97, 193, 257, 353, 449, 577, 641, 769, 1153, 1409, 3457, 7681, 12289, 15361, 23041, 434689, 453377]],
    [13320, [149, 223, 1481, 2221, 3109, 3331, 4441, 4663, 6661, 7253, 7993, 14431, 15541, 16651]],
    [15480, [173, 431, 1033, 1291, 1549, 1721, 7741, 10321, 20641, 25801, 100621, 129001, 250777, 350881]],
    [16920, [283, 941, 1129, 1693, 3761, 4231, 5641, 6299, 8461, 16921, 18049, 20681, 40609, 45121, 70313, 74449]],
    [17640, [29, 43, 71, 127, 197, 239, 281, 421, 491, 883, 1009, 1471, 2647, 3529, 5881, 8821, 18131]],
    [19080, [107, 1061, 3181, 3499, 4241, 6361, 10601, 12721, 18233, 19081, 28621, 57241, 89041, 90631, 168541]],
    [21960, [367, 733, 1831, 2441, 4637, 6101, 7321, 21961, 38431, 51241, 76129, 81131, 188857, 190321, 390889]],
    [25560, [569, 853, 1279, 2131, 2557, 4261, 5113, 7669, 8521, 12071, 12781, 16189, 17041, 25561, 138451]],
    [28440, [317, 1423, 2371, 5689, 6163, 6637, 10271, 10429, 12641, 14221, 33181, 102701, 132247, 132721, 170641]],
    [32040, [179, 1069, 2137, 2671, 7121, 8011, 9613, 28837, 38449, 49663, 64081, 106801, 135281, 138841, 158777, 168211, 208261]],
    [37080, [619, 1031, 1237, 2473, 3709, 7211, 7417, 16481, 18541, 41201, 46351, 55621, 74161, 181693, 370801, 380071, 497491]],
    [38520, [643, 857, 1499, 2141, 3853, 6421, 9631, 12841, 17977, 28463, 59707, 59921, 67411, 74687, 77041, 115561, 154081]],
    [43560, [23, 67, 89, 199, 331, 397, 617, 661, 727, 881, 991, 1453, 2179, 2377, 3631, 4357, 8713, 10891, 15973, 25169, 56629]],
  ],
  index100: [
    [7, [631]],
    [11, [661, 199]],
    [13, [461917, 859]],
    [16, [1153, 193]],
    [23, [487831, 277]],
    [25, [601, 11251]],
    [41, [12301, 68389, 1231]],
    [47, [8461, 79337, 941]],
    [53, [639181, 248041, 90631]],
    [61, [81131, 21961, 7321]],
  ],
  period: "171743220341881937312613861363552000",
};

console.log(JSON.stringify(verify(certificate), null, 2));
