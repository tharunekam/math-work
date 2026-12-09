'use strict';

function run() {
  const squareDistance = (a, b) => (a[0]-b[0])**2n + (a[1]-b[1])**2n;
  const gcd = (a, b) => {
    while (b) [a, b] = [b, a % b];
    return a;
  };
  function board(m, n) {
    const P = m*m-n*n, Q = m*m+n*n, R = 2n*m*n;
    const a = [0n, Q*Q];
    const b = [2n*P*R, P*P-R*R];
    const c = [-2n*P*R, P*P-R*R];
    const endpoints = [a, b, c, ...[a, b, c].map(point => point.map(value => -value))];
    const observers = [[P*Q, 0n], [-P*Q, 0n]];
    const diameterSquared = 4n*Q**4n;
    const penultimateSquared = 4n*P*P*Q*Q;
    for (let i = 0; i < endpoints.length; i++) {
      for (let j = i + 1; j < endpoints.length; j++) {
        const distance = squareDistance(endpoints[i], endpoints[j]);
        if (distance <= 0n) throw Error('coincident endpoints');
        if (j === i + 3) {
          if (distance !== diameterSquared) throw Error('wrong diameter');
        } else if (distance > penultimateSquared) throw Error('noninduced diameter triple');
      }
    }
    const inside = observers.every(observer =>
      endpoints.every(endpoint => squareDistance(observer, endpoint) <= penultimateSquared));
    if (squareDistance(...observers) !== penultimateSquared) throw Error('wrong observer edge');
    return {inside, diameterSquared, penultimateSquared};
  }

  let fixtures = 0, outsideFailures = 0;
  let largest = {numerator: 0n, denominator: 1n, parameters: null};
  for (let m = 2n; m <= 80n; m++) {
    for (let n = 1n; n < m; n++) {
      if (gcd(m, n) !== 1n) continue;
      const P = m*m-n*n, Q = m*m+n*n;
      if (4n*P*P <= 3n*Q*Q) continue;
      const data = board(m, n);
      if (!data.inside) {
        outsideFailures++;
        continue;
      }
      if (4n*data.diameterSquared >= 5n*data.penultimateSquared) {
        throw Error('physical fixture violates the strict five-quarters bound');
      }
      fixtures++;
      if (data.diameterSquared*largest.denominator >
          largest.numerator*data.penultimateSquared) {
        largest = {numerator: data.diameterSquared, denominator: data.penultimateSquared,
          parameters: [Number(m), Number(n)]};
      }
    }
  }
  const guard = board(4n, 1n);
  if (guard.inside || 4n*guard.diameterSquared <= 5n*guard.penultimateSquared) {
    throw Error('missing observer-edge guard fixture');
  }
  const divisor = gcd(largest.numerator, largest.denominator);
  return {integerEightPointFixtures: fixtures, rejectedObserverPlacements: outsideFailures,
    largestSquaredRatio: [String(largest.numerator/divisor), String(largest.denominator/divisor)],
    largestParameters: largest.parameters, violations: 0,
    sixPointGuardExample: {parameters: [4, 1], squaredRatio: ['289', '225']},
    theorem: 'Three induced D-segments and a non-diameter-endpoint L-edge imply 4D^2 < 5L^2'};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
