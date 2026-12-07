// Independent replay for PostageStamp28.md. The external two-stamp range data
// through 24 positive denominations are from Kohonen and Corander, Table 4.
// The final two range entries are the elementary upper bounds 300 and 327.
// Run with Node.js: node check_ordered_tail.js
function orderedTailSearch(depthLimit = 4) {
  const target = 328;
  const points = 28;
  const ranges = [
    0, 2, 4, 8, 12, 16, 20, 26, 32, 40, 46, 54, 64, 72, 80,
    92, 104, 116, 128, 140, 152, 164, 180, 196, 212, 300, 327
  ];
  const upper = [0, ...ranges.map(range => range + 1)];
  const cutoffs = [
    223, 211, 229, 205, 239, 199, 251, 187, 175, 259, 163, 271,
    151, 283, 139, 295, 127, 307, 109, 319, 97, 79, 61, 43, 25
  ];

  // Each earlier rank can contribute at most one unordered pair at this row.
  const lowerPairScores = cutoffs.map(cutoff => upper.map((last, rank) => {
    const row = new Int16Array(last + 1);
    for (let value = rank; value <= last; value++) {
      let score = Number(cutoff <= 2 * value && 2 * value <= target);
      for (let earlier = 0; earlier < rank; earlier++) {
        const minimum = Math.max(earlier, cutoff - value);
        const maximum = Math.min(upper[earlier], value - (rank - earlier), target - value);
        if (minimum <= maximum) score++;
      }
      row[value] = score;
    }
    return row;
  }));

  const suffix = [];
  const occupied = new Uint8Array(2 * target + 1);
  const mixed = new Int16Array(target + 1);
  const firstRow = new Int16Array(target + 1);
  const secondRow = new Int16Array(target + 1);
  const visited = Array(depthLimit + 1).fill(0);
  const surviving = Array(depthLimit + 1).fill(0);

  function canCoverEveryTail() {
    const remaining = points - suffix.length;
    const firstFixed = suffix[suffix.length - 1];
    for (let ti = 0; ti < cutoffs.length; ti++) {
      const cutoff = cutoffs[ti];
      let fixedCount = 0;
      for (let i = 0; i < suffix.length; i++) {
        for (let j = 0; j <= i; j++) {
          const sum = suffix[i] + suffix[j];
          if (cutoff <= sum && sum <= target && !occupied[sum]) {
            occupied[sum] = 1;
            fixedCount++;
          }
        }
      }
      const allowedLast = Math.min(upper[remaining - 1], firstFixed - 1);
      for (let value = 0; value <= allowedLast; value++) {
        let score = 0;
        for (const high of suffix) {
          const sum = value + high;
          if (cutoff <= sum && sum <= target && !occupied[sum]) score++;
        }
        mixed[value] = score;
      }

      // A state indexes the preceding rank's exact value. For the current
      // value x, a prefix maximum over values below x enforces strict order.
      let previous = firstRow;
      let current = secondRow;
      previous[0] = lowerPairScores[ti][0][0] + mixed[0];
      let previousLimit = 0;
      for (let rank = 1; rank < remaining; rank++) {
        const limit = Math.min(upper[rank], firstFixed - (remaining - rank));
        let best = -30000;
        for (let value = rank; value <= limit; value++) {
          if (value - 1 <= previousLimit) best = Math.max(best, previous[value - 1]);
          const diagonal = 2 * value;
          const usedDiagonal = Number(cutoff <= diagonal && diagonal <= target && occupied[diagonal]);
          current[value] = best + lowerPairScores[ti][rank][value] + mixed[value] - usedDiagonal;
        }
        [previous, current] = [current, previous];
        previousLimit = limit;
      }
      let best = -30000;
      for (let value = remaining - 1; value <= previousLimit; value++) {
        best = Math.max(best, previous[value]);
      }

      for (let i = 0; i < suffix.length; i++) {
        for (let j = 0; j <= i; j++) occupied[suffix[i] + suffix[j]] = 0;
      }
      if (best + fixedCount < target - cutoff + 1) return false;
    }
    return true;
  }

  function extend() {
    const depth = suffix.length;
    visited[depth]++;
    if (depth > 0 && !canCoverEveryTail()) return;
    surviving[depth]++;
    if (depth === depthLimit) return;
    const rank = points - 1 - depth;
    const previous = depth ? suffix[depth - 1] - 1 : target;
    for (let value = rank; value <= Math.min(upper[rank], previous); value++) {
      suffix.push(value);
      extend();
      suffix.pop();
    }
  }

  extend();
  return {visited, surviving};
}

console.log(JSON.stringify(orderedTailSearch()));
