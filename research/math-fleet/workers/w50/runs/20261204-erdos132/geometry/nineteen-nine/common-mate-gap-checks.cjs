'use strict';

function run() {
  let fixtures = 0;
  let leastSquaredMargin = Infinity;
  for (let halfChord = 1; halfChord <= 12; halfChord++) {
    for (let innerHeight = 1; innerHeight <= 60; innerHeight++) {
      if (3 * halfChord ** 2 > innerHeight ** 2) continue;
      const smallSquared = halfChord ** 2 + innerHeight ** 2;
      for (let outerHeight = innerHeight + 1; outerHeight <= 70; outerHeight++) {
        const largeSquared = halfChord ** 2 + outerHeight ** 2;
        if (3 * largeSquared > 4 * smallSquared) continue;
        const distance = Math.min(2 * halfChord, outerHeight - innerHeight);
        const delta = largeSquared - smallSquared;
        const squaredMargin = 10 * delta - 109 * distance ** 2;
        // Squaring 7(sqrt(D2)-sqrt(L2)) > 6d is equivalent after
        // checking this positive intermediate term.
        const intermediate = 49 * delta - 36 * distance ** 2;
        const ordinaryMargin = intermediate ** 2 - 7056 * distance ** 2 * smallSquared;
        if (![squaredMargin, intermediate, ordinaryMargin].every(Number.isSafeInteger)) {
          throw Error('fixture exceeds exact integer arithmetic');
        }
        if (squaredMargin <= 0 || intermediate <= 0 || ordinaryMargin <= 0) {
          throw Error('physical common-mate fixture rejected');
        }
        leastSquaredMargin = Math.min(leastSquaredMargin, squaredMargin);
        fixtures++;
      }
    }
  }
  if (!fixtures) throw Error('no fixtures checked');
  return {fixtures, leastSquaredMargin, integerArithmetic: true};
}

module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
