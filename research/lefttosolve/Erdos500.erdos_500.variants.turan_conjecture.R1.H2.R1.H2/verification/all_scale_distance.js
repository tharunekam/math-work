/* Exact weighted edits for all clone ratios M/q >= 1 in the nine-label witness.
   Run with node all_scale_distance.js. The finite test uses integers only. */
"use strict";

function combinations(items, size) {
  const result = [];
  function extend(start, chosen) {
    if (chosen.length === size) {
      result.push(chosen);
      return;
    }
    for (let i = start; i <= items.length - size + chosen.length; i++) {
      extend(i + 1, [...chosen, items[i]]);
    }
  }
  extend(0, []);
  return result;
}

function certifyAllScales() {
  const light = [0, 1, 2, 3];
  const heavy = [4, 5, 6, 7, 8];
  const vertices = [...light, ...heavy];
  const sizes = [564, 1081, 1081, 690, 237, 237, 395, 120, 288];
  const edges = new Set(("012 014 015 017 018 024 025 027 028 034 035 036 047 048 057 058 " +
    "067 068 126 134 136 137 138 146 156 167 178 234 236 237 238 246 " +
    "256 267 268 278 345 348 356 357 358 468 478 568 578").split(" "));
  const legal = n => n === 0 || n === 2 || n === 3;
  const sum = values => values.reduce((s, n) => s + n, 0);
  const weight = triple => triple.reduce((p, v) => p * sizes[v], 1);
  const bit = (mask, i) => (mask >> i) & 1;
  const indices = n => Array.from({length: n}, (_, i) => i);
  const maskOf = faces => sum(faces.map((t, i) => Number(edges.has(t.join(""))) << i));
  const indexSets = (small, large) => large.map(t => small.flatMap((s, i) =>
    s.every(v => t.includes(v)) ? [i] : []));
  function requireFact(test, message) {
    if (!test) throw new Error(message);
  }
  const triples = combinations(vertices, 3);
  const quartets = combinations(vertices, 4);
  const lp = combinations(light, 2), lt = combinations(light, 3);
  const hp = combinations(heavy, 2), ht = combinations(heavy, 3), hq = combinations(heavy, 4);
  const heavyTripleIndices = indexSets(hp, ht);
  const heavyQuartetIndices = indexSets(ht, hq);
  const lightTripleIndices = indexSets(lp, lt);
  const allHeavy = maskOf(ht);
  const baselineRows = light.map(a => maskOf(hp.map(p => [a, ...p])));
  const baselineMiddle = lp.map(p => maskOf(heavy.map(h => [...p, h])));
  const baselineInner = maskOf(lt);
  const cleanHeavy = indices(1 << ht.length).filter(mask =>
    heavyQuartetIndices.every(faces => legal(sum(faces.map(i => bit(mask, i))))));
  requireFact(cleanHeavy.length === 173, "wrong heavy graph count");

  function costTable(parts) {
    return indices(1 << parts.length).map(mask => sum(parts.map((n, i) => n * bit(mask, i))));
  }
  const heavyCosts = costTable(ht.map(weight));
  const rowCosts = light.map(a => costTable(hp.map(p => weight([a, ...p]))));
  const middleCosts = lp.map(p => costTable(heavy.map(h => weight([...p, h]))));
  const innerCosts = costTable(lt.map(weight));
  const legalInner = indices(16).filter(m => legal(sum(light.map(i => bit(m, i)))));
  const minimumInner = Math.min(...legalInner.map(m => innerCosts[m ^ baselineInner]));

  function defects(graph) {
    return quartets.filter(q => !legal(sum(combinations(q, 3).map(t => Number(graph.has(t.join("")))))))
      .map(q => q.join(""));
  }
  const repair = new Set(edges);
  const changes = ["023", "134", "234", "345", "346", "347"];
  for (const name of changes) {
    if (repair.has(name)) repair.delete(name); else repair.add(name);
  }
  const layers = [0, 0, 0, 0];
  for (const t of triples) {
    if (edges.has(t.join("")) !== repair.has(t.join(""))) {
      layers[t.filter(i => heavy.includes(i)).length] += weight(t);
    }
  }
  requireFact(defects(edges).join(",") === "0123" && defects(repair).length === 0, "witness or repair");
  requireFact(layers.join(",") === "420681960,353551860,122974560,0" && layers[0] === minimumInner,
    "wrong attained coefficients");

  // For a fixed heavy graph, a row describes the ten heavy pairs incident to one light label.
  const legalRows = new Map(cleanHeavy.map(h => [h, indices(1024).filter(r =>
    heavyTripleIndices.every((pairs, i) => legal(bit(h, i) + sum(pairs.map(j => bit(r, j))))))]));
  const middleCache = new Map();
  function middleOptions(pair, row1, row2) {
    const key = [pair, Math.min(row1, row2), Math.max(row1, row2)].join(",");
    if (!middleCache.has(key)) {
      const options = indices(32).filter(m => hp.every(([i, j], k) =>
        legal(bit(row1, k) + bit(row2, k) + bit(m, i - 4) + bit(m, j - 4))));
      middleCache.set(key, options.map(m => [m, middleCosts[pair][m ^ baselineMiddle[pair]]])
        .sort((a, b) => a[1] - b[1]));
    }
    return middleCache.get(key);
  }
  function checkInequality(multipliers) {
    const [d, a, b, c] = multipliers;
    const bound = a * layers[2] + b * layers[1] + c * layers[0];
    // Every clean graph differs on the light quartet, regardless of its other faces.
    const budget = bound - c * minimumInner;
    const counts = {heavy_graphs: 0, four_rows: 0, six_middle_rows: 0};
    for (const h of cleanHeavy) {
      const heavyCost = d * heavyCosts[h ^ allHeavy];
      if (heavyCost >= budget) continue;
      counts.heavy_graphs++;
      const rows = light.map(i => legalRows.get(h).map(r => [r, rowCosts[i][r ^ baselineRows[i]]])
        .filter(([, price]) => heavyCost + a * price < budget).sort((x, y) => x[1] - y[1]));

      function checkMiddle(chosenRows, subtotal) {
        const options = lp.map(([u, v], i) => middleOptions(i, chosenRows[u], chosenRows[v]));
        function extendMiddle(chosen, cost) {
          if (chosen.length < 6) {
            for (const [m, price] of options[chosen.length]) {
              if (cost + b * price >= budget) break;
              extendMiddle([...chosen, m], cost + b * price);
            }
            return;
          }
          counts.six_middle_rows++;
          // There are exactly four free inner bits. Every other quartet was tested above.
          for (const m of legalInner) {
            if (cost + c * innerCosts[m ^ baselineInner] >= bound) continue;
            const clean = lightTripleIndices.every((pairs, i) => heavy.every(v =>
              legal(bit(m, i) + sum(pairs.map(j => bit(chosen[j], v - 4))))));
            requireFact(!clean, "counterexample for weights " + multipliers.join(","));
          }
        }
        extendMiddle([], subtotal);
      }
      function extendRows(chosen, cost) {
        if (chosen.length === 4) {
          counts.four_rows++;
          checkMiddle(chosen, cost);
          return;
        }
        for (const [r, price] of rows[chosen.length]) {
          if (cost + a * price >= budget) break;
          extendRows([...chosen, r], cost + a * price);
        }
      }
      extendRows([], heavyCost);
    }
    return {multipliers_from_three_heavy_to_zero: multipliers, attained_bound: bound, ...counts};
  }
  const inequalities = [[1,1,1,1], [3,2,1,0], [12,8,5,3], [4,1,0,0], [4,2,1,0]]
    .map(checkInequality);
  return {class_weights: sizes, heavy_graphs: cleanHeavy.length, changes,
    attained_layers_from_zero_to_three_heavy: layers, minimum_inner_weight: minimumInner, inequalities};
}

if (typeof process !== "undefined" && typeof module !== "undefined" && require.main === module) {
  process.stdout.write(JSON.stringify(certifyAllScales(), null, 2) + "\n");
}
