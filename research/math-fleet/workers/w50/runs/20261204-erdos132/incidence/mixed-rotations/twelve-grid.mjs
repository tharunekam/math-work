/** Cyclotomic arithmetic in Z[s]/(s^4-s^2+1), where s=exp(pi i/6). */
function add(a, b) {
  return a.map((x, i) => x + b[i]);
}

function neg(a) {
  return a.map(x => -x);
}

function mul(a, b) {
  const out = Array(7).fill(0);
  for (let i = 0; i < 4; i++)
    for (let j = 0; j < 4; j++) out[i + j] += a[i] * b[j];
  for (let i = 6; i >= 4; i--) {
    out[i - 2] += out[i];
    out[i - 4] -= out[i];
  }
  return out.slice(0, 4);
}
const one = [1, 0, 0, 0],
  s = [0, 1, 0, 0],
  roots = [one];
for (let i = 1; i < 12; i++) roots.push(mul(roots[i - 1], s));

function root(k) {
  return roots[(k % 12 + 12) % 12];
}

function difference(k, a, u) {
  return add(add(root(u), root(k * u)), neg(root(a * u)));
}

function norm(k, a) {
  const value = [1, 5, 7, 11].map(u => difference(k, a, u)).reduce(mul, one);
  if (value.slice(1).some(x => x !== 0)) throw Error('nonrational norm');
  return value[0];
}
const sets = [];
for (let bits = 1; bits < 4096; bits++) {
  const dirs = Array.from({
    length: 12
  }, (_, i) => i).filter(i => (bits >> i) & 1);
  if (dirs.every(i => dirs.every(j => Math.min(Math.abs(i - j), 12 - Math.abs(i - j)) <= 2)))
    sets.push(dirs);
}
const triples = sets.filter(x => x.length === 3);
if (Math.max(...sets.map(x => x.length)) !== 3 || triples.length !== 12)
  throw Error('incorrect grid cap');
if (triples.some(t => !t.some(k => t.includes((k + 1) % 12) && t.includes((k + 2) % 12))))
  throw Error('nonconsecutive triple');
const witnesses = [
  [5, 0],
  [6, 2],
  [8, 0],
  [9, 2]
].map(([k, a]) => {
  const n = norm(k, a);
  if (n !== 4) throw Error('dyadic witness failed');
  return {
    step: k,
    endpoint: a,
    displacement_coefficients: difference(k, a, 1),
    norm: n
  };
});
console.log(JSON.stringify({
  nonempty_permitted_stars: sets.length,
  trivalent_stars: triples,
  witnesses
}, null, 2));
