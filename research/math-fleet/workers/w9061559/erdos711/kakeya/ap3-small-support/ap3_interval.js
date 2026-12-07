"use strict";
// Finite certificate for eleven-row subfamilies in intervals of length >= 3n.
const {assert, plus, minus, times, quotient, gcd, positiveDifferences} =
  require("./ap3_support.js");
const {extend, startingFamilies, summarize} = require("./ap3_transfer.js");

function bandScore(points) {
  if (new Set(points).size !== points.length) return -1;
  const steps = positiveDifferences(points);
  let best = 0;
  for (const q of steps) {
    const count = steps.filter(d => d <= q && times(11,d) > times(3,q)).length;
    best = Math.max(best, count);
  }
  return best;
}
function familyBand(families) {
  let best = 0, sample = null, samples = 0, maxWalls = 0;
  for (const points of families) {
    const walls = new Map(), differences = [];
    function wall(x, y) {
      if (x === 0 || y === 0 || Math.sign(x) === Math.sign(y)) return;
      const divisor = gcd(x,y);
      const ratio = [quotient(Math.abs(y),divisor), quotient(Math.abs(x),divisor)];
      walls.set(ratio.join(","), ratio);
    }
    for (let i=0; i<points.length; ++i) for (let j=0; j<i; ++j) {
      const difference = points[i].map((v,k) => minus(v,points[j][k]));
      differences.push(difference);
      wall(...difference);
      for (let k=0; k<points.length; ++k) if (k!==i && k!==j) {
        const midpoint = points[k].map((v,t) =>
          minus(minus(times(2,v), points[i][t]), points[j][t]));
        wall(...midpoint);
      }
    }
    for (const a of differences) for (const b of differences)
      for (const sign of [-1,1]) {
        wall(...a.map((x,i) => plus(x,times(sign,b[i]))));
        wall(...a.map((x,i) => plus(times(11,x),times(times(sign,3),b[i]))));
      }
    const ordered = [...walls.values()].sort(([a,b],[c,d]) =>
      minus(times(a,d),times(c,b)));
    const tests = ordered.slice();
    let left = [0,1];
    for (const right of [...ordered,[1,0]]) {
      tests.push([plus(left[0],right[0]), plus(left[1],right[1])]);
      left = right;
    }
    maxWalls = Math.max(maxWalls, ordered.length);
    for (const [u,v] of tests) {
      const actual = points.map(([a,b]) => plus(times(a,u),times(b,v)));
      const score = bandScore(actual);
      ++samples;
      if (score > best) {
        best = score;
        sample = {u,v,points:actual};
      }
    }
  }
  return {best,sample,samples,maxWalls};
}
function runInterval() {
  const eight = startingFamilies(), nine = extend(eight,8);
  const ten = extend(nine,11);
  // If there is no AP using the fresh point, a nine-site set can still
  // have score eight when its original eight sites are themselves maximal.
  const freePointFamilies = [];
  for (const a of eight.scalar) if (positiveDifferences(a).length===8)
    for (const sign of [-1,1])
      freePointFamilies.push([...a.map(x => [x,0]),[0,sign]]);
  const extra = extend({scalar:[],families:freePointFamilies},11);
  const scalars = new Map(), families = new Map();
  for (const batch of [ten,extra]) {
    for (const a of batch.scalar) scalars.set(a.join(","),a);
    for (const a of batch.families) families.set(JSON.stringify(a),a);
  }
  const highEleven = extend({scalar:[...scalars.values()], families:[...families.values()]},14);
  const sharpTwelve = extend(highEleven,18);
  assert(highEleven.families.length===0 && sharpTwelve.families.length===0 &&
    sharpTwelve.stats.max===18 && sharpTwelve.scalar.length===2, "unexpected twelve-site maximum");
  const extensibleThirteen = extend(sharpTwelve,0);
  const thirteenExample = extensibleThirteen.scalar.find(a =>
    positiveDifferences(a).length===extensibleThirteen.stats.max);
  const continuation = {eleven:summarize(highEleven), twelve:summarize(sharpTwelve),
    twelveMaximizers:sharpTwelve.scalar.map(sites=>({sites,steps:positiveDifferences(sites)})),
    thirteenFromTwelveMaximizers:summarize(extensibleThirteen),
    thirteenLowerWitness:thirteenExample, thirteenLowerSteps:positiveDifferences(thirteenExample)};
  const scalarHistogram = {};
  for (const a of scalars.values()) {
    const score = bandScore(a);
    scalarHistogram[score] = (scalarHistogram[score] || 0) + 1;
  }
  const scalarMaximum = Math.max(...Object.keys(scalarHistogram).map(Number));
  const parametric = familyBand(families.values());
  assert(scalarMaximum < 11 && parametric.best < 11,"eleven comparable steps found");
  return {nine:summarize(nine),ten:summarize(ten),
    freeNineFamilies:freePointFamilies.length, freeTen:summarize(extra),
    distinctScalarShapes:scalars.size, distinctParameterFamilies:families.size,
    scalarHistogram,scalarMaximum,parametric,continuation,
    minimumPotentiallyDeficientRowsInAnInterval:12};
}
module.exports = {bandScore,familyBand,runInterval};
if (require.main===module) process.stdout.write(JSON.stringify(runInterval(),null,2)+"\n");
