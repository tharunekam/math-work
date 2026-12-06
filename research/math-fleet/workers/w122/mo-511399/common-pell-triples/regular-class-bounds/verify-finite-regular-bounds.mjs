import { readFileSync } from 'node:fs';

const catalog = JSON.parse(readFileSync(
  new URL('../resonant-square-height.json', import.meta.url), 'utf8'
));

function reconstructModel({parameters}) {
  const {m, T, g, A, E, j} = parameters;
  const heightSquared = BigInt(m);
  const scale = BigInt(g), first = BigInt(A), second = BigInt(E);
  const a = scale * first, b = scale * second;
  const pell = 1n + 2n * heightSquared * second;
  let P = 1n, Q = 1n;
  for (let i = 0; i > j; i--) {
    [P, Q] = [pell * P - a * Q, pell * Q - b * P];
  }
  const u = (P * P - 1n) / a;
  const w = pell * u + P * Q;
  const third = (a + b + 2n * (pell + 1n) * w) / scale;
  const regular = scale * w / (heightSquared * second);
  if (third !== first + second + first * second * regular) {
    throw Error('Regular input failed at T=' + T);
  }
  return {h: Math.sqrt(Number(heightSquared)), T, first, second, third, scale};
}

function boundInput({h, T, first, second, third, scale}) {
  const N = BigInt(h * h) * second * third;
  const threshold = 20n * second ** 9n;
  if (N <= threshold) return null;

  const target = 2n * N * N;
  let J = 1, numerator = N, denominator = threshold;
  while (numerator < target * denominator && J < 1500) {
    J++;
    numerator *= N;
    denominator *= threshold;
  }
  if (numerator < target * denominator) return null;
  const base = 260n * N * second ** 3n * third * scale ** 2n * first * second ** 2n;
  const bound = 2 * J * base.toString().length;
  return {h, T, decimalDigitsC: third.toString().length, J, bound, covered: bound < 5000000};
}

const result = catalog.models.map(reconstructModel).map(boundInput).filter(row => row?.covered);
console.log(JSON.stringify(result, null, 2));
