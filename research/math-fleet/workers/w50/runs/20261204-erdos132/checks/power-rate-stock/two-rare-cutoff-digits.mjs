// Evaluate Erdos132.New.bigN exactly as defined in Factory commit 8c50928c.
// Compare the published parameter for two rare distances with the fixed-target candidate.
const maximum = (...values) => values.reduce((largest, next) => next > largest ? next : largest);

function cutoff(k, target) {
  const alphaInv = 4n * k * (2n * k - 1n);
  const kappa = 10n ** 7n * alphaInv ** 2n;
  const J = 2n * kappa + 2n;
  const Q = (kappa * J) ** 2n;
  const gInv = 4n * Q ** 2n * J;
  const betaInv = 6n * alphaInv * gInv;
  const K = 10n ** 6n * betaInv;
  const M = 1600n * K ** 2n + 1n;
  const H = 6000n ** 3n * 2n ** 68n * K ** 24n * M ** 34n;
  const conicBound = 16n * 758n ** 3n;
  const circleBound = 96n ** 3n;
  const base = maximum(
    2n * J ** 2n,
    4096n * Q ** 19n * J,
    circleBound * kappa ** 3n * gInv ** 4n,
    100n * H * betaInv,
  );
  const block = base + 2n - base % 2n;
  const F = 2n * block ** 6n;
  const xiInv = maximum(10n ** 5n * alphaInv * block * F, 8n * 10n ** 8n * K * betaInv);
  const tXi = xiInv + 1n;
  const bigN = maximum(
    2n * (k - 1n) ** 2n + 3n,
    3840n ** 3n * tXi ** 10n + 4n * tXi * (k - 1n),
    conicBound * xiInv ** 4n,
    4n * xiInv + 1n,
    3n * 10n ** 6n * alphaInv * block * F ** 4n + 1n,
  );
  return bigN + 3n + 2n * target ** 2n;
}

function summarize(k, target) {
  const n = cutoff(k, target);
  const bits = n.toString(2).length;
  // The approximation selects a starting power. Exact inequalities determine the answer.
  let digits = Math.floor((bits - 1) * Math.log10(2)) + 1;
  while (n >= 10n ** BigInt(digits)) digits++;
  while (n < 10n ** BigInt(digits - 1)) digits--;
  return {
    k: Number(k),
    digits,
    bits,
    first25: String(n / 10n ** BigInt(digits - 25)),
    last25: String(n % 10n ** 25n).padStart(25, '0'),
    density: Number(4n * k * (2n * k - 1n)),
    required: Number(4n * (target * (4n * target - 3n) + 1n)),
  };
}

for (const k of [3n, 6n]) console.log(JSON.stringify(summarize(k, 2n)));
