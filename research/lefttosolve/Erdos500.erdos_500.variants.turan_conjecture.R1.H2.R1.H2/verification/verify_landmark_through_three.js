/* Exhaustive finite check of the W390Landmark predictor.
   Run with node verify_landmark_through_three.js.
   Enumerates every labeled Bool color and symmetric natural-valued shared
   array satisfying w(x,y) = color(y) + shared(x,y) and w(x,y) <= 3.
   The query and both samples range over the entire host with replacement.
   The right-hand sides below are the corresponding finite Lean bounds. */

"use strict";

function requireBound(condition, name, context) {
  if (!condition) throw new Error(name + ": " + JSON.stringify(context));
}

function tuples(n, k) {
  if (k === 0) return [[]];
  const result = [];
  for (const prefix of tuples(n, k - 1)) {
    for (let x = 0; x < n; x++) result.push([...prefix, x]);
  }
  return result;
}

function enumerateModels(n, visit) {
  const pairs = [];
  for (let x = 0; x < n; x++) {
    for (let y = x; y < n; y++) pairs.push([x, y]);
  }
  for (let bits = 0; bits < 2 ** n; bits++) {
    const color = Array.from({length: n}, (_, i) => (bits >> i) & 1);
    const shared = Array.from({length: n}, () => Array(n).fill(0));
    function fill(i) {
      if (i === pairs.length) {
        visit(color, shared);
        return;
      }
      const [x, y] = pairs[i];
      // Both directed weights must be at most three, including on the diagonal.
      const max = 3 - Math.max(color[x], color[y]);
      for (let h = 0; h <= max; h++) {
        shared[x][y] = h;
        shared[y][x] = h;
        fill(i + 1);
      }
    }
    fill(0);
  }
}

function blankCounts() {
  return {
    hosts: 0,
    minorityBounds: 0,
    directMistakeBounds: 0,
    fallbackBounds: 0,
    wrongOccurrenceBounds: 0,
    highForceMissBounds: 0,
    landmarkErrorBounds: 0
  };
}

function verifyOrder(n) {
  const counts = blankCounts();
  const samples = [0, 1, 2].map(k => tuples(n, k));
  enumerateModels(n, (color, shared) => {
    counts.hosts++;
    const w = shared.map(row => row.map((h, y) => h + color[y]));
    const forcing = w.map(row => row.filter(v => v !== 2).length);
    let badPivots = 0;
    for (let x = 0; x < n; x++) {
      for (let y = 0; y < n; y++) {
        const sum = w[x][y] + color[x];
        if (sum === 1 || sum === 4) badPivots++;
      }
    }

    for (let k = 0; k <= 2; k++) {
      let forcedWrongSum = 0;
      const missedHighSum = Array(n + 2).fill(0);
      const directErrors = [0, 1, 2].map(() => [0, 0]);
      for (const s of samples[k]) {
        const forced = w.map(row => {
          for (const y of s) {
            if (row[y] !== 2) return Number(row[y] === 1);
          }
          return -1;
        });

        const unresolved = [[], []];
        let forcedWrong = 0;
        for (let x = 0; x < n; x++) {
          if (forced[x] === -1) unresolved[color[x]].push(x);
          else if (forced[x] !== color[x]) forcedWrong++;
        }
        forcedWrongSum += forcedWrong;
        const minority = Math.min(unresolved[0].length, unresolved[1].length);
        for (let r = 0; r <= n + 1; r++) {
          const high = unresolved.flat().filter(x => forcing[x] > r).length;
          missedHighSum[r] += high;
          requireBound(minority <= 2 * r + high, "unresolved_minority", {n,color,shared,r,s});
          counts.minorityBounds++;
        }

        for (let l = 0; l <= 2; l++) {
          for (const dflt of [0, 1]) {
            let fallbackLoss = 0;
            let mistakes = 0;
            for (const t of samples[l]) {
              let fallback = dflt;
              for (const y of t) {
                if (forced[y] === -1) {
                  fallback = color[y];
                  break;
                }
              }
              fallbackLoss += unresolved[1 - fallback].length;
              // Evaluate every query from the two samples and its actual color.
              for (let x = 0; x < n; x++) {
                const predicted = forced[x] === -1 ? fallback : forced[x];
                if (predicted !== color[x]) mistakes++;
              }
            }
            requireBound(mistakes <= n ** l * forcedWrong + fallbackLoss,
              "mistakes_le summed over auxiliary samples", {n,color,shared,s,l,dflt});
            requireBound((l + 1) * fallbackLoss <= ((l + 1) * 2 * minority + n) * n ** l,
              "fallback_count_uniform", {n,color,shared,s,l,dflt});
            counts.directMistakeBounds++;
            counts.fallbackBounds++;
            directErrors[l][dflt] += mistakes;
          }
        }
      }

      const occurrenceBound = k * n ** Math.max(0, k - 1) * badPivots;
      requireBound(forcedWrongSum <= occurrenceBound, "sum_forcedWrong_le", {n,color,shared,k});
      counts.wrongOccurrenceBounds++;
      for (let r = 0; r <= n + 1; r++) {
        const missBound = n * Math.max(0, n - r) ** k;
        requireBound(missedHighSum[r] <= missBound, "sum_missedHigh_le", {n,color,shared,k,r});
        counts.highForceMissBounds++;
        for (let l = 0; l <= 2; l++) {
          const right = (l + 1) * n ** l * occurrenceBound
            + ((l + 1) * 4 * r + n) * n ** l * n ** k
            + (l + 1) * 2 * n ** l * missBound;
          for (const dflt of [0, 1]) {
            requireBound((l + 1) * directErrors[l][dflt] <= right,
              "landmark_error_count", {n,color,shared,k,r,l,dflt});
            counts.landmarkErrorBounds++;
          }
        }
      }
    }
  });
  return counts;
}

function verify() {
  const byOrder = [0, 1, 2, 3].map(n => ({n, ...verifyOrder(n)}));
  const totals = blankCounts();
  for (const row of byOrder) {
    for (const name of Object.keys(totals)) totals[name] += row[name];
  }
  return {
    module: "W390Landmark",
    sourceSha256: "007622cd552099772da946f7f73df7263f6dfe0528473297dcf3a8f4517d3343",
    sampleLengths: [0,1,2],
    rRange: "0 through n + 1 inclusive",
    defaults: [0,1],
    byOrder,
    totals,
    result: "pass"
  };
}

if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
module.exports = {verify};
