'use strict';

// All quantities are integral. Scale (twice) the target inequality by two.
function verify(limit, maxWeight) {
  let walks = 0;
  function visit(length, left, right, score, leftCubes, rightCubes) {
    const d = left - right;
    const defect = (left + right) ** 3 - 2 * score;
    if (2 * d ** 3 + rightCubes > 2 * defect ||
        -2 * d ** 3 + leftCubes > 2 * defect) {
      throw Error('signed budget failed');
    }
    walks++;
    if (length === limit) return;
    for (let w = 0; w <= maxWeight; w++) {
      const common = score + 6*w*left*right;
      visit(length + 1, left + w, right, common + 3*w*w*right, leftCubes+w**3,rightCubes);
      visit(length + 1, left, right + w, common + 3*w*w*left, leftCubes,rightCubes+w**3);
    }
  }
  visit(0,0,0,0,0,0);
  let sharp = 0;
  for (let t = 0; t <= 12; t++) {
    for (let d = 0; d <= 12; d++) {
      const score = 3*(2*t)**2*t + 6*(t+d)*t*(2*t) + 3*(t+d)**2*(2*t);
      if (4*score + 2*d**3 + (2*t)**3 !== 2*(4*t+d)**3) throw Error('equality failed');
      sharp++;
    }
  }
  return {walks, equalityCases:sharp};
}
console.log(JSON.stringify(verify(6,3)));
