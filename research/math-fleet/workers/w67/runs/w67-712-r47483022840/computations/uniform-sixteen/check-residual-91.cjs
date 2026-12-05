'use strict';

function deviations(h) {
  const wantedSquare = 27 - 2 * h;
  const values = [];
  const profiles = [];
  function walk(low, count, sum, squares) {
    if (squares > wantedSquare || sum + count * low > -5) return;
    if (count === 0) {
      if (sum === -5 && squares === wantedSquare) profiles.push(values.slice());
      return;
    }
    for (let u = low; u <= Math.floor(Math.sqrt(wantedSquare - squares)); ++u) {
      values.push(u);
      walk(u, count - 1, sum + u, squares + u * u);
      values.pop();
    }
  }
  walk(-Math.floor(Math.sqrt(wantedSquare)), 16, 0, 0);
  return profiles;
}

function checkResidual() {
  const counts = [];
  for (const h of [3, 4]) {
    const profiles = deviations(h);
    let largestNegativeMass = 0, largestNumberOfPossibleBlankDegreeOne = 0;
    for (const profile of profiles) {
      const loss = profile.reduce((a, u) => a + Math.max(-u, 0), 0);
      largestNegativeMass = Math.max(largestNegativeMass, loss);
      if (loss > 11) throw Error('Unexpected negative mass');
      if (loss === 11) {
        const zeros = profile.filter(u => u === 0).length;
        largestNumberOfPossibleBlankDegreeOne = Math.max(largestNumberOfPossibleBlankDegreeOne, zeros);
      }
    }
    if (largestNumberOfPossibleBlankDegreeOne > (h === 3 ? 1 : 0)) {
      throw Error('Outside blank-degree lower bound failed');
    }
    counts.push({holes: h, profiles: profiles.length, largestNegativeMass,
      largestNumberOfPossibleBlankDegreeOne});
  }

  // If v meets all but one exceptional triple, every one of the three
  // points of that triple must individually complete a two-point cover.
  const budgets = [];
  for (let b = 0; b <= 10; ++b) {
    const vertexCost = Math.max(0, 4 * b - 23);
    const otherCost = Math.max(0, 4 * (15 - b) - 23);
    if (vertexCost + 3 * otherCost <= 16) budgets.push([b, vertexCost, otherCost]);
  }
  if (JSON.stringify(budgets) !== '[[9,13,1]]') throw Error('Unexpected cover budget');
  return {deviationProfiles: counts, singleMissingTripleBudgets: budgets};
}

console.log(JSON.stringify(checkResidual(), null, 2));
