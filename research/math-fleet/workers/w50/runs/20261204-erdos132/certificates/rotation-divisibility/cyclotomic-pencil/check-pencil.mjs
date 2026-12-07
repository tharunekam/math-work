// Build four rational pencil curves and compare translated intersections for displacements modulo quarter turns. Coordinates are cleared to one integer scale.
const audit = function audit() {
  const gcd = (a, b) => {
    if (a < 0n) a = -a;
    if (b < 0n) b = -b;
    while (b) {
      [a, b] = [b, a % b]
    }
    return a
  };
  const rationalPoints = new Map();

  function add(X, Y, D) {
    if (!D) return;
    if (D < 0n) {
      D = -D;
      X = -X;
      Y = -Y
    }
    const g = gcd(D, gcd(X, Y));
    X /= g;
    Y /= g;
    D /= g;
    rationalPoints.set([X, Y, D].join(','), [X, Y, D])
  }
  add(0n, 0n, 1n);
  add(1n, 0n, 1n);
  for (let a = -9; a <= 9; a++)
    for (let b = 1; b <= 8; b++)
      if (a && gcd(BigInt(a), BigInt(b)) === 1n) {
        for (const [x, y] of [
            [1, 0],
            [0, 1],
            [1, 1],
            [1, -1]
          ]) {
          const X = BigInt(b + x * a),
            Y = BigInt(y * a),
            B = BigInt(b);
          add(B * X, -B * Y, X * X + Y * Y)
        }
      } const base = [...rationalPoints.values()],
    D = base.reduce((d, [, , e]) => d / gcd(d, e) * e, 1n),
    S = base.map(([x, y, d]) => [x * (D / d), y * (D / d)]);
  const t = new Map();
  let unique = 0,
    pair = 0,
    maximum = 0;
  for (const [x, y] of S) {
    let h = 0;
    for (const v of [y, x * x + y * y - D * x, x * x + y * y - D * x - D * y, x * x + y * y - D *
        x + D * y
      ])
      if (v === 0n) h++;
    if (!h) throw Error('pencil');
    if (h === 1) unique++;
  }
  for (let i = 0; i < S.length; i++)
    for (let j = i + 1; j < S.length; j++) {
      let x = S[i][0] - S[j][0],
        y = S[i][1] - S[j][1];
      if (x < 0n || (!x && y < 0n)) {
        x = -x;
        y = -y
      }
      if (y < 0n) {
        [x, y] = [-y, x]
      }
      if (!x) {
        x = y;
        y = 0n
      }
      const key = [x, y].join(',');
      const rec = t.get(key) || {
        x,
        y,
        h: 0,
        k: 0
      };
      if (S[i][1] || S[j][1]) rec.k++;
      else rec.h++;
      t.set(key, rec);
      pair++
    }
  const lineCount = S.filter(([x, y]) => !y).length;
  let diagonal = 0;
  for (const r of t.values()) {
    if (r.h > lineCount - 1) throw Error('line bound');
    if (r.x * r.x + r.y * r.y !== D * D && r.k > 60) throw Error('translated pencil bound');
    if (r.y !== 0n) {
      diagonal++;
      if (r.k + r.h > 60) throw Error('off-axis bound');
      maximum = Math.max(maximum, r.k + r.h)
    }
  }
  return {
    root_group_order: 4,
    sites: S.length,
    unique_pencil_memberships: unique,
    line_sites: lineCount,
    unordered_pairs: pair,
    quarter_turn_displacement_orbits: t.size,
    non_axis_orbits: diagonal,
    maximum_non_axis_orbit_multiplicity: maximum,
    proved_bound: 60
  }
};
console.log(JSON.stringify(audit(), null, 2));
