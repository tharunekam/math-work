'use strict';

function physicalPencils(local) {
  const points = 13, linesThroughPoint = 6, planesThroughPoint = 143, planesThroughLine = 13;
  const singleIntersections = points*(planesThroughLine-linesThroughPoint);
  const disjointThroughPoint = planesThroughPoint - 26 - singleIntersections;
  const maxPointDegree = Math.floor((disjointThroughPoint-1+linesThroughPoint)/2);
  const uniformEdgeUpper = Math.floor(points*maxPointDegree/3);
  const momentBudget = 3*uniformEdgeUpper;

  const relaxedMin = Array.from({length: 14}, (_,s) =>
    Math.min(...local.models.map(model=>model.minimumLines[s])));
  const certifiedMin = relaxedMin.map((n,s) => Math.max(n, Math.ceil((12*s-78)/4)));
  const triangleScore = certifiedMin.map((lines,s) => s*(s-1)*(s-2)/6 - lines);
  function best(total, budget, maxWeight) {
    const dp = Array.from({length: total+1}, () => new Int16Array(budget+1).fill(-1));
    dp[0].fill(0);
    for (let n = 1; n <= total; n++) {
      for (let k = 1; k <= Math.min(n, maxWeight); k++) {
        const cost = k*(k-1)/2;
        for (let b = cost; b <= budget; b++) {
          if (dp[n-k][b-cost] >= 0) {
            dp[n][b] = Math.max(dp[n][b], dp[n-k][b-cost] + triangleScore[k]);
          }
        }
      }
    }
    return dp[total][budget];
  }
  const upperByLargest = [2,3,4,5,6,7,8,9,13].map(t => ({
    t, flags: triangleScore[t]+best(169-t,momentBudget-t*(t-1)/2,Math.min(t,17-t))
  }));
  const flagsPerOrderedPair = Math.max(...upperByLargest.map(row=>row.flags));
  if (disjointThroughPoint !== 26 || maxPointDegree !== 15 || uniformEdgeUpper !== 65 ||
      momentBudget !== 195 || flagsPerOrderedPair !== 352) throw new Error('Numerical certificate');
  return {disjointThroughPoint, maxPointDegree, uniformEdgeUpper, momentBudget, certifiedMin,
    upperByLargest, flagsPerOrderedPair, commonPlaneRange: [6,4*uniformEdgeUpper-138]};
}

if (require.main === module) {
  console.log(JSON.stringify(physicalPencils(require('./receipt.json')), null, 2));
}
