export function fastInverse(K) {
  const D = K.D,
    phi = K.z(D).v.map(x => -x).concat(1n);
  const cut = a => {
    while (a.length && a[a.length - 1] === 0n) a.pop();
    return a
  };
  const gcd = (a, b) => {
    while (b) {
      const c = a % b;
      a = b;
      b = c
    }
    return a < 0n ? -a : a
  };

  function reduce(r, s) {
    let d = 0n;
    for (const v of [r, s])
      for (const x of v) {
        if (d === 1n) return;
        d = gcd(d, x)
      }
    if (d > 1n) {
      for (const v of [r, s])
        for (let i = 0; i < v.length; i++) v[i] /= d
    }
  }
  const minus = (a, b, v, w, j) => cut(Array.from({
    length: Math.max(a.length, b.length + j)
  }, (_, i) => v * (a[i] || 0n) - w * (b[i - j] || 0n)));
  const memo = new Map();

  function inv(x) {
    const key = K.key(x);
    if (memo.has(key)) return memo.get(key);
    let a = phi.slice(),
      s = [],
      b = cut(x.v.slice()),
      t = [1n];
    if (!b.length) throw Error('inverse zero');
    while (b.length > 1) {
      while (a.length >= b.length) {
        const j = a.length - b.length,
          aa = a.at(-1),
          bb = b.at(-1),
          d = gcd(aa, bb);
        a = minus(a, b, bb / d, aa / d, j);
        s = minus(s, t, bb / d, aa / d, j);
        reduce(a, s)
      }
      if (!a.length) throw Error('nonunit in field');
      [a, b] = [b, a];
      [s, t] = [t, s]
    }
    const r = K.rat(Array.from({
      length: D
    }, (_, i) => (t[i] || 0n) * x.d), b[0]);
    if (t.length > D || !K.eq(K.mul(r, x), K.one)) throw Error('invalid Bezout inverse');
    memo.set(key, r);
    return r
  }
  return {
    ...K,
    inv,
    div: (a, b) => K.mul(a, inv(b))
  }
}
export function runTower(model, phase, cyclotomic, report, useLensSieve = false) {
  const M = model.m,
    lookup = new Map();
  for (const [t, j, n] of phase.rows) {
    lookup.set(t + "," + j, BigInt(n));
    lookup.set((-t) + "," + ((M - j) % M), BigInt(n));
  }
  const base = fastInverse(cyclotomic(M)),
    field = m => {
      if (m !== M) throw Error("field mismatch");
      return base
    };

  function mixedNonreal(M, powers, cyclotomic) {
    const K = cyclotomic(M),
      one = K.one;
    const add = K.add,
      mul = K.mul,
      sub = K.sub;
    const scale = (x, n) => K.rat(x.v, x.d * BigInt(n));
    const sqrt5 = add(one, mul(K.cn(2), add(K.z(M / 5), K.z(-M / 5))));
    const ir3 = add(one, mul(K.cn(2), K.z(M / 3)));
    const h = scale(add(one, mul(sqrt5, ir3)), 4);
    const g = M % 4 === 0 ? scale(mul(add(one, K.z(M / 4)), add(sqrt5, ir3)), 4) : h;
    if (!K.eq(K.abs2(g), one)) throw Error('generator modulus');
    if (M % 4 === 0 && !K.eq(mul(g, g), mul(K.z(M / 4), h))) throw Error('generator square');
    const signed = [0, ...powers, ...powers.map(x => -x)],
      constants = [],
      byPhase = new Map(),
      sites = new Map();
    let spokePairs = 0;

    function norm(x) {
      const n = K.U.reduce((a, u) => mul(a, K.sigma(x, u)), one);
      if (n.v.slice(1).some(v => v !== 0n)) throw Error('norm');
      return n
    }
    // At a physical site, both |1-b| and |1-b/c| are strictly smaller
    // than |1-c| at every embedding. Disjoint rigorous intervals can
    // eliminate a pair before assembling its two reciprocal field elements.
    const cosines = useLensSieve ? certifyRealOrder(M, K, true) : [];
    const precision = 10n ** 60n, coarse = 1000000000n;
    function enclosure(x) {
      if (!useLensSieve) return null;
      let error = 0n;
      for (const a of x.v) error += (a < 0n ? -a : a) * 8192n;
      const den = x.d * precision;
      return K.U.map(k => {
        let sum = 0n;
        for (let j = 0; j < x.v.length; j++) {
          if (x.v[j]) sum += x.v[j] * cosines[(k*j) % M];
        }
        const lo = Number((sum-error)*coarse/den - 1n);
        const hi = Number((sum+error)*coarse/den + 1n);
        if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi)) throw Error('interval range');
        return [lo,hi];
      });
    }
    const gates = new Map();
    for (let c = 1; c < M; c++) {
      const dc = sub(one, K.z(c));
      const n = norm(dc);
      gates.set(c, [dc, n.v[0], K.inv(dc), enclosure(K.z(c))])
    }
    const max = Math.max(...powers),
      gp = [one];
    for (let i = 1; i <= max; i++) gp.push(mul(gp[i - 1], g));
    for (const t of signed) {
      const base = t < 0 ? K.sigma(gp[-t], -1) : gp[t],
        good = [];
      for (let j = 0; j < M; j++) {
        if (!lookup.has(t + "," + j)) continue;
        const b = mul(base, K.z(j)),
          delta = sub(one, b);
        if (K.eq(delta, K.zero)) continue;
        const n = {
          v: [lookup.get(t + "," + j)]
        };
        if (![...gates.values()].some(([, k]) => k % n.v[0] === 0n)) continue;
        good.push(j);
        byPhase.set(t + ',' + j, {
          b,
          inv: K.inv(delta),
          intervals: enclosure(b),
          num: n.v[0]
        })
      }
      constants.push({
        t,
        exponents: good
      })
    }
    for (const t of signed) {
      for (let j = 0; j < M; j++) {
        const x = byPhase.get(t + ',' + j);
        if (!x) continue;
        for (let c = 1; c < M; c++) {
          const y = byPhase.get(t + ',' + ((j - c + M) % M));
          if (!y) continue;
          const [dc, nn] = gates.get(c);
          if (nn % x.num !== 0n || nn % y.num !== 0n) continue;
          if (useLensSieve && gates.get(c)[3].some(([lo], k) =>
              x.intervals[k][1] <= lo || y.intervals[k][1] <= lo)) continue;
          const u = mul(dc, x.inv),
            v = mul(mul(K.neg(dc), K.z(-c)), y.inv);
          if (u.d !== 1n || v.d !== 1n) continue;
          const z = K.mul(K.sub(one, x.b), gates.get(c)[2]);
          if (!K.eq(K.mul(K.sub(one, z), v), one)) throw Error('chart signs');
          if (K.eq(z, K.sigma(z, -1))) continue;
          spokePairs++;
          const key = K.key(z);
          if (!sites.has(key)) sites.set(key, {
            t,
            j,
            c,
            power_basis: z.v.map(String),
            den: z.d.toString()
          });
        }
      }
    }
    return {
      M,
      potential: tally(constants),
      post_integral_pairs: spokePairs,
      nonreal_without_diameter_filter: sites.size,
      phase_rows: constants,
      sites: [...sites.values()]
    };

    function tally(x) {
      return x.reduce((a, r) => a + r.exponents.length, 0)
    }
  }

  function certifyRealOrder(M, K, allCosines = false) {
    const scale = 10n ** 60n;

    function at(k) {
      let l = 0n,
        h = 0n,
        t = k;
      for (let i = 0; i < 110; i++) {
        const v = scale / (t * BigInt(2 * i + 1));
        if (i % 2) {
          l -= v + 1n;
          h -= v
        } else {
          l += v;
          h += v + 1n
        }
        t *= k * k
      }
      return [l - 1n, h + 1n]
    }
    const a = at(5n),
      b = at(239n),
      l = 16n * a[0] - 4n * b[1],
      h = 16n * a[1] - 4n * b[0],
      pi = (l + h) / 2n;
    if (h - l > 3000n) throw Error('pi');

    function cosine(i) {
      const k = Math.min(i, M - i),
        pos = 4 * k <= M;
      const x = pi * BigInt(pos ? 2 * k : M - 2 * k) / BigInt(M);
      let term = scale,
        v = scale;
      for (let j = 1; j <= 60; j++) {
        term = term * x * x / (scale * scale * BigInt(2 * j * (2 * j - 1)));
        v += j % 2 ? -term : term
      }
      return pos ? v : -v
    }
    if (allCosines) return Array.from({length: M}, (_, j) => cosine(j));
    const c = Array.from({
      length: K.D
    }, (_, i) => cosine(i));
    return function sign(v) {
      if (K.eq(v, K.zero)) return 0;
      let s = 0n,
        e = 0n;
      for (let j = 0; j < v.v.length; j++) {
        s += c[j] * v.v[j];
        e += (v.v[j] < 0n ? -v.v[j] : v.v[j]) * 8192n
      }
      if (s > e) return 1;
      if (s < -e) return -1;
      throw Error('unresolved algebraic sign')
    }
  }

  function physicallyFilter(M, out, cyclotomic, certifyRealOrder) {
    const K = cyclotomic(M),
      sign = certifyRealOrder(M, K),
      sites = [],
      ln = K.one,
      pair = new Map();

    function smaller(v) {
      const q = K.sub(ln, K.abs2(v)),
        key = K.key(q);
      if (!pair.has(key)) pair.set(key, K.U.every(k => sign(K.sigma(q, k)) > 0));
      return pair.get(key)
    }
    for (const site of out.sites) {
      const z = K.rat(site.power_basis.map(BigInt), BigInt(site.den));
      if (smaller(z) && smaller(K.sub(ln, z))) {
        const d = K.sub(K.inv(z), K.inv(K.sigma(z, -1)));
        const norm = K.U.reduce((a, k) => K.mul(a, K.sigma(d, k)), K.one);
        if (norm.v[0] < 1n || norm.d !== 1n) throw Error('spoke coefficient');
        sites.push({
          ...site,
          recovery_norm: norm.v[0].toString()
        })
      }
    }
    return {
      M,
      raw: out.sites.length,
      strict: sites.length,
      sites,
      maximum_real_recovery_norm: sites.reduce((v, s) => BigInt(s.recovery_norm) > v ? BigInt(s.recovery_norm) : v, 0n).toString()
    }
  }

  function realSiteCensus(M, powers, anchors, cyclotomic, certifyRealOrder) {
    const K = cyclotomic(M),
      sign = certifyRealOrder(M, K),
      one = K.one,
      add = K.add,
      sub = K.sub,
      mul = K.mul,
      scale = (x, n) => K.rat(x.v, x.d * BigInt(n));
    const r5 = add(one, mul(K.cn(2), add(K.z(M / 5), K.z(-M / 5)))),
      ir3 = add(one, mul(K.cn(2), K.z(M / 3)));
    const h = scale(add(one, mul(r5, ir3)), 4),
      g = M % 4 === 0 ? scale(mul(add(one, K.z(M / 4)), add(r5, ir3)), 4) : h;

    function norm(x) {
      const n = K.U.reduce((a, k) => mul(a, K.sigma(x, k)), one);
      if (n.v.slice(1).some(v => v !== 0n)) throw Error('bad norm');
      return n
    }
    const norms = [...new Set(anchors.sites.map(x => x.recovery_norm))].map(BigInt);
    if (norms.some(n => n > 2n ** BigInt(K.D))) throw Error('larger real recovery norm requires extended bound');
    const max = Math.max(...powers),
      gp = [one],
      gammas = [];
    for (let i = 1; i <= max; i++) gp.push(mul(gp[i - 1], g));
    for (const t of [0, ...powers, ...powers.map(x => -x)]) {
      const b = t < 0 ? K.sigma(gp[-t], -1) : gp[t];
      for (let j = 0; j < M; j++) {
        if (!lookup.has(t + "," + j)) continue;
        const v = sub(one, mul(b, K.z(j)));
        if (K.eq(v, K.zero)) continue;
        const n = lookup.get(t + "," + j);
        if (norms.some(q => q % n === 0n)) gammas.push({
          num: n,
          factor: K.inv(v)
        })
      }
    }
    const all = new Map(),
      rows = [],
      cache = new Map();
    let candidates = 0,
      integral = 0;

    function check(I) {
      const key = K.key(I);
      if (cache.has(key)) return cache.get(key);
      let x = null;
      if (!K.eq(I, K.zero) && !K.eq(I, one)) {
        if (!K.eq(I, K.sigma(I, -1))) throw Error('nonreal real coefficient');
        const u = sub(I, one);
        if (K.U.every(k => sign(K.sigma(u, k)) > 0) && norm(u).v[0] === 1n) x = K.inv(I)
      }
      cache.set(key, x);
      return x
    }
    for (const b of anchors.sites) {
      const z = K.rat(b.power_basis.map(BigInt), BigInt(b.den)),
        left = K.inv(z),
        right = K.sigma(left, -1),
        L = sub(left, right),
        N = BigInt(b.recovery_norm),
        ids = new Set();
      for (const a of gammas) {
        if (N % a.num !== 0n) continue;
        candidates++;
        const I = add(right, mul(L, a.factor));
        if (I.d !== 1n) continue;
        integral++;
        const x = check(I);
        if (x) {
          const k = K.key(x);
          if (!all.has(k)) all.set(k, {
            power_basis: x.v.map(String),
            den: x.d.toString()
          });
          ids.add(k)
        }
      }
      rows.push({
        anchor: [b.t, b.j, b.c],
        recovered: [...ids].sort()
      })
    }
    return {
      M,
      anchors: anchors.sites.length,
      admissible_evaluated_phases: gammas.length,
      global_norm_bounds: norms.map(String),
      tested: candidates,
      integral,
      distinct_real_sites: all.size,
      sites: [...all.values()],
      rows
    }
  }

  function scanAnchoredCliques(M, complexRows, realRows, cyclotomic, certifyRealOrder) {
    const K = cyclotomic(M),
      sign = certifyRealOrder(M, K),
      one = K.one;
    const toK = b => K.rat(b.power_basis.map(BigInt), BigInt(b.den));
    const Z = [K.zero, one, ...complexRows.sites.map(toK), ...realRows.sites.map(toK)];
    const keys = new Map(Z.map((v, i) => [K.key(v), i]));
    if (keys.size !== Z.length) throw Error('duplicate vertex');
    const realStart = 2 + complexRows.sites.length,
      table = new Map(),
      lengths = new Map(),
      allSigns = new Map();
    let tests = 0,
      accepted = 0;

    function edge(i, j) {
      if (i < j)[i, j] = [j, i];
      const idx = i * Z.length + j;
      if (table.has(idx)) return table.get(idx);
      const w = K.sub(Z[i], Z[j]),
        q = K.abs2(w),
        skey = K.key(q);
      let good = allSigns.get(skey);
      if (good === undefined) {
        const z = K.sub(one, q);
        good = K.U.every(k => sign(K.sigma(z, k)) >= 0);
        allSigns.set(skey, good)
      }
      let id = -1;
      if (good) {
        const inv = K.inv(w);
        if (inv.d === 1n) {
          const dir = K.mul(w, K.sigma(inv, -1));
          if ((dir.d & (dir.d - 1n)) === 0n) {
            if (!lengths.has(skey)) lengths.set(skey, lengths.size);
            id = lengths.get(skey)
          }
        }
      }
      tests++;
      if (id >= 0) accepted++;
      table.set(idx, id);
      return id
    }
    const hist = {},
      winners = [];
    let nvis = 0,
      low = 0,
      budget = 0,
      proved = 0,
      largestTested = 0;

    function colorCap(cand) {
      const colors = [];
      for (const i of cand) {
        let found = false;
        for (const row of colors) {
          if (row.every(j => edge(i, j) < 0)) {
            row.push(i);
            found = true;
            break
          }
        }
        if (!found) colors.push([i])
      }
      return colors.length
    }

    function search(P, cand, counts) {
      nvis++;
      const cap = P.length + colorCap(cand),
        D = counts.size;
      if (cap < 11) {
        low++;
        return
      }
      if (2 * D > cap) {
        budget++;
        return
      }
      if (P.length >= 11) {
        largestTested = Math.max(largestTested, P.length);
        const rare = [...counts.values()].filter(x => x <= P.length).length;
        hist[P.length] = (hist[P.length] || 0) + 1;
        if (rare < 2) winners.push({
          sites: P,
          rare
        })
      }
      if (!cand.length) return;
      for (let k = 0; k < cand.length; k++) {
        const v = cand[k],
          cs = new Map(counts);
        for (const u of P) {
          const l = edge(v, u);
          if (l < 0) throw Error('bad clique');
          cs.set(l, (cs.get(l) || 0) + 1)
        }
        const next = cand.slice(k + 1).filter(x => edge(x, v) >= 0);
        search([...P, v], next, cs)
      }
    }
    for (let k = 0; k < complexRows.sites.length; k++) {
      const anchor = 2 + k,
        ids = realRows.rows[k].recovered.map(key => keys.get(key));
      if (ids.some(x => x === undefined || x < realStart)) throw Error('bad real selector');
      const cand = [...Array.from({
        length: realStart - anchor - 1
      }, (_, i) => anchor + i + 1), ...ids].filter(i => edge(i, anchor) >= 0 && edge(i, 0) >= 0 && edge(i, 1) >= 0);
      const counts = new Map();
      for (const [i, j] of [
          [0, 1],
          [0, anchor],
          [1, anchor]
        ]) {
        const l = edge(i, j);
        if (l < 0) throw Error('bad anchor');
        counts.set(l, (counts.get(l) || 0) + 1)
      }
      search([0, 1, anchor], cand, counts)
    }
    return {
      M,
      total_sites: Z.length,
      complex_sites: complexRows.sites.length,
      real_extras: realRows.sites.length,
      tested_pair_constraints: tests,
      accepted_pairs: accepted,
      positive_length_ids: lengths.size,
      partial_cliques: nvis,
      small_upper_bound: low,
      pair_budget_prunes: budget,
      inspected_histogram: hist,
      largest_inspected: largestTested,
      winners
    }
  }

  function summary(exponents, nonreal, physical, real, cliques) {
    const valuationCount = {};
    for (const row of physical.sites) valuationCount[row.t] = (valuationCount[row.t] || 0) + 1;
    return {
      m: exponents.m,
      exponent_bound: exponents.directMax,
      admissible_exponents: exponents.feasible,
      spoke_parameters: nonreal.potential,
      ...(useLensSieve ? {integral_nonreal_after_lens_sieve: nonreal.sites.length} : {integral_nonreal_pairs: nonreal.sites.length}),
      physical_nonreal: physical.sites.length,
      physical_valuations: valuationCount,
      max_real_recovery_norm: physical.maximum_real_recovery_norm,
      real_recovery_norms: real.global_norm_bounds,
      real_phase_parameters: real.admissible_evaluated_phases,
      real_tests: real.tested,
      real_integral: real.integral,
      real_sites: real.distinct_real_sites,
      cliques
    };
  }

  const powers = phase.positiveExponents;
  const n = mixedNonreal(M, powers, field);
  report("nonreal", n.sites.length);
  const ph = physicallyFilter(M, n, field, certifyRealOrder);
  report("physical", ph.strict);
  const r = realSiteCensus(M, powers, ph, field, certifyRealOrder);
  report("real", r.distinct_real_sites);
  const c = scanAnchoredCliques(M, ph, r, field, certifyRealOrder);
  return {
    summary: summary(model, n, ph, r, c),
    physical: ph,
    real: r
  };
}
