"use strict";

function factorColor(m, a, b) {
  const q = 2 * m - 1;
  if (a === q) return (2 * b) % q;
  if (b === q) return (2 * a) % q;
  return (a + b) % q;
}

function pencilMatching(m) {
  const q = 2 * m - 1;
  if (m === 4) return [[q, 0], [1, 3], [2, 6], [4, 5]];

  const pairs = [[q, 0]];
  const k = m / 2;
  for (let i = 1; i < m; i++) {
    let paired = i;
    if (m % 2 === 0) {
      if (i === k) paired = k + 1;
      else if (i === k + 1) paired = k + 2;
      else if (i === k + 2) paired = k;
    }
    pairs.push([i, m - 1 + paired]);
  }
  return pairs;
}

function verify() {
  let matchingPairs = 0;
  let stars = 0;
  let starEdges = 0;
  let canonicalChecks = 0;

  for (let m = 3; m <= 2000; m++) {
    const pairs = pencilMatching(m);
    const tips = pairs.flat();
    const colors = pairs.map(([a, b]) => factorColor(m, a, b));
    if (pairs.length !== m || new Set(tips).size !== 2 * m ||
        tips.some(t => t < 0 || t >= 2 * m) ||
        new Set(colors).size !== m) {
      throw new Error("Matching failed for m=" + m);
    }
    matchingPairs += m;
  }

  for (let m = 1; m <= 101; m++) {
    for (let a = 0; a < 2 * m; a++) {
      const colors = [];
      for (let b = 0; b < 2 * m; b++) {
        if (a !== b) colors.push(factorColor(m, a, b));
      }
      if (new Set(colors).size !== 2 * m - 1) {
        throw new Error("Incident color collision for m=" + m + ", tip=" + a);
      }
      stars++;
      starEdges += colors.length;
    }
  }

  for (let m = 3; m <= 20; m++) {
    const q = 2 * m - 1;
    const hub = 2 * m;
    const distinguished = new Set(
      pencilMatching(m).map(([a, b]) => Math.min(a, b) + "," + Math.max(a, b))
    );
    const lines = [];
    for (let a = 0; a <= q; a++) {
      for (let b = a + 1; b <= q; b++) {
        const marked = distinguished.has(a + "," + b);
        lines.push({
          points: marked ? [a, b, hub] : [a, b],
          color: factorColor(m, a, b)
        });
      }
    }
    for (let i = 0; i < lines.length; i++) {
      for (let j = i + 1; j < lines.length; j++) {
        const a = lines[i];
        const b = lines[j];
        canonicalChecks++;
        if (a.color === b.color && a.points.some(p => b.points.includes(p))) {
          throw new Error("Completed-pencil collision for m=" + m);
        }
      }
    }
  }

  return {
    matching_m_range: [3, 2000],
    matching_pair_checks: matchingPairs,
    round_robin_m_range: [1, 101],
    star_checks: stars,
    incident_edge_color_checks: starEdges,
    pencil_m_range: [3, 20],
    full_line_pair_checks: canonicalChecks,
    m4_matching: pencilMatching(4),
    m6_matching: pencilMatching(6),
    m6_colors: pencilMatching(6).map(([a, b]) => factorColor(6, a, b)),
    native_status: "Generic Lean proof pending native elaboration"
  };
}

console.log(JSON.stringify(verify(), null, 2));
