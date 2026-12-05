// Exact arithmetic in F_p[X]/(X^3+aX^2+bX+c) for the four proper three-point subsets.
const examples = [
  { exponents: [1, 4, 14], p: 7, cubic: [1, 0, 5, 2], lambda: 4 },
  { exponents: [0, 4, 14], p: 3, cubic: [1, 1, 1, 2], lambda: 2 },
  { exponents: [0, 1, 14], p: 11, cubic: [1, 1, 3, 1], lambda: 7 },
  { exponents: [0, 1, 4], p: 3, cubic: [1, 1, 1, 2], lambda: 2 },
];
function verify(example) {
  const {exponents, p, cubic: [, a, b, c], lambda} = example;
  const mod = n => ((n % p) + p) % p;
  const base = Array.from({length: p}, (_, i) => i);
  if (base.some(t => mod(((t + a) * t + b) * t + c) === 0)) throw Error('reducible cubic');
  const powers = [[1, 0, 0]];
  for (let exponent = 1; exponent <= exponents.at(-1); exponent++) {
    const [u, v, w] = powers.at(-1);
    powers.push([mod(-c * w), mod(u - b * w), mod(v - a * w)]);
  }
  const points = exponents.map(e => powers[e]);
  if (new Set(points.map(z => z.join(','))).size !== 3) throw Error('repeated point');
  const direction = points[1].map((v, i) => mod(v - points[0][i]));
  const along = (v, t) => v.every((z, i) => mod(points[0][i] + t * direction[i]) === z);
  if (!along(points[2], lambda)) throw Error('points off line');
  if (base.some(t => along([0, 0, 0], t))) throw Error('line through zero');
  return {...example, points};
}
console.log(JSON.stringify({command: 'node verify_four_point_subsets.mjs', examples: examples.map(verify)}, null, 2));
