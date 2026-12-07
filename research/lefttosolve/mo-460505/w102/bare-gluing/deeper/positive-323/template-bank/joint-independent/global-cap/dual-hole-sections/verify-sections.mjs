// Checked with no external packages. Run with: node verify-sections.mjs
function verifySections() {
  const powers = [1, 3, 9, 27, 81, 243, 729];
  const order = 2187;
  const digits = Array.from({length: order}, (_, x) =>
    powers.map(p => Math.floor(x / p) % 3));
  const encode = coordinates => coordinates.reduce((v, d, i) => v + powers[i] * d, 0);
  const neg = digits.map(coordinates => encode(coordinates.map(d => (3 - d) % 3)));
  const representative = x => Math.min(x, neg[x]);
  const add = (x, y) => encode(digits[x].map((d, i) => (d + digits[y][i]) % 3));
  const dot = (a, x) => digits[a].reduce((sum, d, i) => sum + d * digits[x][i], 0) % 3;
  const axes = Array.from({length: order - 1}, (_, i) => i + 1)
    .filter(x => x === representative(x));
  function check(condition, description) {
    if (!condition) throw Error(description);
  }
  function localHost(basis) {
    // A vector with one, two or three nonzero basis coordinates represents
    // a diagonal, a leaf or a short point, respectively.
    const byWeight = [null, new Set(), new Set(), new Set()];
    for (let k = 1; k < 27; k++) {
      const coefficients = digits[k].slice(0, 3);
      let x = 0;
      coefficients.forEach((a, i) => {
        if (a !== 0) x = add(x, a === 1 ? basis[i] : neg[basis[i]]);
      });
      const weight = coefficients.filter(x => x !== 0).length;
      byWeight[weight].add(representative(x));
    }
    const [, holes, leaves, shorts] = byWeight;
    check(holes.size === 3 && leaves.size === 6 && shorts.size === 4, 'host basis');
    const signed = new Map();
    for (const d of holes) signed.set(d, -1);
    for (const x of leaves) signed.set(x, 1);
    const qualifying = new Set();
    const histogram = {};
    for (const a of axes) {
      const inSection = X => [...X].filter(x => dot(a, x) === 0).length;
      const counts = [inSection(shorts), inSection(holes), inSection(leaves)];
      const [s, d, l] = counts;
      const good = s === 4 || (s === 1 && d === 0);
      check(l - d === 3 * Number(good), 'leaf minus hole');
      const norm = basis.reduce((sum, v) => sum + dot(a, v) ** 2, 0) % 3;
      check(good === (norm === 0), 'isotropic normal');
      if (good) qualifying.add(a);
      histogram[counts] = (histogram[counts] || 0) + 1;
    }
    check(qualifying.size === 364, 'single-host hyperplane count');
    return {shorts, signed, qualifying, histogram};
  }

  const [e1,e2,e3,e4,e5,e6,e7] = powers;
  const short = add(add(e1,e2),e3);
  const a = [e1,e2,e3];
  const direct = [e4,e5,e6];
  const common = [e4,e5,add(short,neg[add(e4,e5)])];
  const mixed = [add(e1,e4),add(e2,e5),e7];
  const triples = [
    ['direct and mixed', [a, direct, mixed]],
    ['three hosts with one common short', [a, common, [e6,e7,add(short,neg[add(e6,e7)])]]],
    ['shared short and a mixed third', [a, common, mixed]],
    ['three disjoint hosts sharing a six-dimensional span', [a, direct, [add(e1,e4),add(e2,e5),add(e3,e6)]]]
  ];
  const checks = [];
  for (const [shape, bases] of triples) {
    const hosts = bases.map(localHost);
    for (let i=0; i<3; i++) for (let j=0; j<i; j++) {
      const A=hosts[i], B=hosts[j];
      check([...A.signed.keys()].every(x => !B.signed.has(x) && !B.shorts.has(x)) &&
        [...A.shorts].every(x => !B.signed.has(x)), 'nonshort host intersection');
      const common = [...A.qualifying].filter(x => B.qualifying.has(x));
      check(common.length === 121, 'two-host count');
    }
    const [A,B,C]=hosts;
    let count=0, signedCount=0;
    for (const [x,sx] of A.signed) for (const [y,sy] of B.signed) {
      // The two other projective points of the line through x and y.
      for (const z of [representative(add(x,y)),representative(add(x,neg[y]))]) {
        if (C.signed.has(z)) {
          count++;
          signedCount += sx * sy * C.signed.get(z);
        }
      }
    }
    const common = [...A.qualifying].filter(x => B.qualifying.has(x) && C.qualifying.has(x)).length;
    check(common === 40 + 3 * signedCount, 'three-host character identity');
    checks.push({shape,bases,projective_collinear_triples:count,signed_count:signedCount,
      common_good_hyperplanes:common});
  }
  const sumN = 109 * 364;
  const sumSq = sumN + 109 * 108 * 121;
  check(1093 * sumSq - sumN ** 2 === 26063208, 'variance');
  check(sumSq - 145 * sumN + 36 * 109 * 1093 === 0, 'quadratic sum');
  check((sumN - 36 * 1093) % 73 !== 0, 'nonconcentration');
  return {hyperplanes:1093,projective_host_slice_histogram:localHost(a).histogram,
    each_good_hyperplanes:364,each_pair_good_hyperplanes:121,sum_n:sumN,
    sum_n_squared:sumSq,variance_numerator:26063208,variance_denominator:1093**2,
    forced_minimum_at_most:35,forced_range_at_least:10,triple_checks:checks};
}
console.log(JSON.stringify(verifySections()));
