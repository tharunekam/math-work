// Price the original scaled diagonal certificate on arbitrary physical site counts.
export function scaledStarMaster(options = {}) {
  return function price({
    V,
    S,
    n,
    pol,
    physicalTerm,
    LP,
    activeColumnOracle,
    nb,
    sharpPolicies,
    weightedSharpPolicies
  }) {
    const N = V.length,
      cols = [],
      chosen = new Set(),
      stars = [],
      known = new Set();
    const scale = options.scaling ?? S.map(() => 1);
    if (scale.length !== N || !scale.every(v => Number.isSafeInteger(v) && v > 0)) throw Error(
      'invalid ray scaling');

    function addColumn(k) {
      if (!chosen.has(k)) {
        chosen.add(k);
        cols.push(k);
      }
    }
    for (let k = 0; k < pol.length; k += Math.max(1, Math.floor(pol.length / 30))) addColumn(k);

    function dot(i, j, k) {
      const {
        Y,
        D
      } = pol[k];
      let v = 0;
      for (let a = 0; a < n; a++) v += Y[i * n + a] * D[j * n + a];
      return v;
    }

    function addStar(i, neighbors) {
      const J = neighbors.slice().sort((a, b) => a - b),
        key = i + ':' + J.join(',');
      if (known.has(key)) return false;
      known.add(key);
      const total = scale[i] + J.reduce((a, j) => a + scale[j], 0);
      const costs = [];

      function evaluate(k) {
        let s = scale[i] * dot(i, i, k) / S[i];
        for (const j of J) s += scale[j] * dot(i, j, k) / S[j];
        return 25 * s / (4 * S[i] * total);
      }
      stars.push({
        i,
        J,
        total,
        value(k) {
          return costs[k] ?? (costs[k] = evaluate(k));
        }
      });
      return true;
    }
    for (let i = 0; i < N; i += Math.max(1, Math.floor(N / 25))) addStar(i, []);

    function violations(y) {
      const diag = Array(N).fill(0),
        bad = Array.from({
          length: N
        }, () => []);
      for (let i = 0; i < N; i++)
        for (let j = 0; j <= i; j++) {
          let u = 0;
          for (const [k, w] of y) u += w * dot(i, j, k);
          const e = 25 * u / (4 * S[i] * S[j]) - 1;
          if (i === j) {
            diag[i] = e;
            continue;
          }
          if (e > 1e-9) {
            bad[i].push([j, e]);
            bad[j].push([i, e]);
          }
        }
      const violation = [];
      for (let i = 0; i < N; i++) {
        if (diag[i] > 1e-9) violation.push([diag[i], i, []]);
        const js = bad[i];
        if (!js.length) continue;
        js.sort((a, b) => b[1] - a[1]);
        let gain = diag[i] * scale[i],
          den = scale[i],
          worst = -Infinity,
          stop = 0;
        for (let j = 0; j < js.length; j++) {
          const [k, ex] = js[j];
          gain += ex * scale[k];
          den += scale[k];
          if (gain / den > worst) {
            worst = gain / den;
            stop = j + 1;
          }
        }
        if (worst > 1e-9) violation.push([worst, i, js.slice(0, stop).map(x => x[0])]);
      }
      return violation.sort((a, b) => b[0] - a[0]);
    }

    function exact(y, weights) {
      if (weights.some(w => !Number.isSafeInteger(w) || w <= 0)) return null;
      const W = weights.reduce((a, b) => a + b, 0),
        max = Math.max(...S);
      if (!Number.isSafeInteger(25 * W * max * max)) return null;

      function gcd(a, b) {
        while (b)[a, b] = [b, a % b];
        return a;
      }
      const lcm = S.reduce((v, s) => v / gcd(v, BigInt(s)) * BigInt(s), 1n),
        f = S.map((s, i) => lcm * BigInt(scale[i]) / BigInt(s));
      const residual = Array(N).fill(0n);
      let neg = 0;
      for (let i = 0; i < N; i++)
        for (let j = 0; j <= i; j++) {
          let u = 0;
          for (let a = 0; a < y.length; a++) u += weights[a] * dot(i, j, y[a][0]);
          const b = 4 * W * S[i] * S[j] - 25 * u;
          if (!Number.isSafeInteger(b)) throw Error('unsafe exact residual');
          if (i === j) residual[i] += BigInt(b) * f[i];
          else if (b < 0) {
            neg++;
            residual[i] += BigInt(b) * f[j];
            residual[j] += BigInt(b) * f[i];
          }
        }
      if (residual.some(x => x < 0n)) return null;
      const proof = {
        n: N,
        terms: y.map(([k], a) => physicalTerm(pol[k], weights[a], V))
      };
      if (neg) {
        proof.method = 'diagonal-dominance';
        proof.negative_pairs = neg;
        if (scale.some(x => x !== 1)) proof.scaling = scale;
      }
      return proof;
    }
    let ranking = [],
      lastWeights = [],
      schurTries = 0;
    for (let t = 0; t < (options.rounds ?? 110); t++) {
      const z = LP(stars.map(s => cols.map(k => s.value(k))), stars.map(() => 1), cols.map(() => 1));
      if (z.s !== 0 || !(z.val > 0)) break;
      const y = z.x.map((w, i) => [cols[i], w / z.val]).filter(x => x[1] > 1e-9);
      lastWeights = y;
      if (1 / z.val > 1 + 1e-9) {
        ranking = pol.map((_, k) => [k, stars.reduce((s, row, j) => s + row.value(k) * z.dual[j] / z.val,
          0)]).sort((a, b) => a[1] - b[1]);
        const extra = ranking.filter(([k, v]) => !chosen.has(k) && v < 1 / z.val - 1e-9).slice(0, 9);
        if (extra.length) {
          extra.forEach(([k]) => addColumn(k));
          continue;
        }
        if (activeColumnOracle) {
          const edges = new Map();
          for (let j = 0; j < stars.length; j++)
            if (z.dual[j] > 1e-9) {
              const {
                i,
                J,
                total
              } = stars[j];
              for (const v of [i, ...J]) {
                const key = Math.max(i, v) * N + Math.min(i, v);
                edges.set(key, (edges.get(key) ?? 0) + z.dual[j] / z.val * scale[v] / total);
              }
            }
          const dual = [...edges].map(([key, weight]) => ({
            i: Math.floor(key / N),
            j: key % N,
            weight
          }));
          const extraPolicies = activeColumnOracle({
            V,
            S,
            nb,
            pol,
            ranking,
            dual,
            dualValue: 1 / z.val,
            sharpPolicies,
            weightedSharpPolicies
          });
          if (extraPolicies.length) {
            for (const q of extraPolicies) {
              addColumn(pol.length);
              pol.push(q);
            }
            continue;
          }
        }
        break;
      }
      const bad = violations(y);
      if (options.schur && schurTries < 12 && bad.length && bad[0][0] < 0.15 && S.every((_, i) => 25 * y
          .reduce((z, [k, w]) => z + w * dot(i, i, k), 0) <= 4 * S[i] * S[i] + 1e-7)) {
        schurTries++;
        const certified = options.schur({
          V,
          S,
          n,
          pol,
          physicalTerm,
          dot
        }, y);
        if (certified) return {
          proof: certified
        };
      }
      if (bad.length) {
        let appended = false;
        for (const [, i, js] of bad.slice(0, 12)) appended = addStar(i, js) || appended;
        if (appended) continue;
        break;
      }
      for (const den of [100, 1000, 10000, 100000, 1000000, 10000000]) {
        const proof = exact(y, y.map(([_, w]) => Math.round(w * den)));
        if (proof) return {
          proof
        };
      }
      const tight = stars.map(star => [Math.abs(1 - y.reduce((u, [k, w]) => u + w * star.value(k), 0)),
        star]).filter(q => q[0] < 1e-6).sort((a, b) => a[0] - b[0]);

      function gcd(a, b) {
        a = a < 0n ? -a : a;
        b = b < 0n ? -b : b;
        while (b)[a, b] = [b, a % b];
        return a;
      }

      function fraction(a, b) {
        if (b < 0n) {
          a = -a;
          b = -b;
        }
        const g = gcd(a, b);
        return [a / g, b / g];
      }
      const system = [];
      for (const [, star] of tight) {
        const i = star.i,
          J = [i, ...star.J],
          L = J.reduce((l, j) => l / gcd(l, BigInt(S[j])) * BigInt(S[j]), 1n);
        let a = y.map(([k]) => J.reduce((v, j) => v + BigInt(4 * S[i] * S[j] - 25 * dot(i, j, k)) * BigInt(
          scale[j]) * (L / BigInt(S[j])), 0n));
        for (const [c, r] of system)
          if (a[c]) {
            const t = a[c];
            a = a.map((v, j) => r[c] * v - t * r[j]);
            const g = a.reduce(gcd, 0n);
            if (g > 1n) a = a.map(v => v / g);
          }
        const c = a.findIndex(x => x !== 0n);
        if (c < 0) continue;
        system.push([c, a]);
        system.sort((x, y) => x[0] - y[0]);
        for (const trial of [1000, 1000000, 1000000000]) {
          const q = y.map(([, w]) => [BigInt(Math.round(w * trial)), 1n]);
          for (let h = system.length - 1; h >= 0; h--) {
            const [col, r] = system[h];
            let t = [0n, 1n];
            for (let j = col + 1; j < q.length; j++)
              if (r[j]) t = fraction(t[0] * q[j][1] + r[j] * q[j][0] * t[1], t[1] * q[j][1]);
            q[col] = fraction(-t[0], t[1] * r[col]);
          }
          if (q.some(([v]) => v <= 0n)) continue;
          const den = q.reduce((v, [, b]) => v / gcd(v, b) * b, 1n),
            w = q.map(([a, b]) => a * (den / b)),
            g = w.reduce(gcd, 0n);
          const proof = exact(y, w.map(a => Number(a / g)));
          if (proof) return {
            proof
          };
        }
      }
      break;
    }
    if (options.onStall && lastWeights.length) options.onStall({
      lastWeights,
      dot,
      scale
    });
    return {
      top: ranking.slice(0, 40).map(x => pol[x[0]])
    };
  };
}
