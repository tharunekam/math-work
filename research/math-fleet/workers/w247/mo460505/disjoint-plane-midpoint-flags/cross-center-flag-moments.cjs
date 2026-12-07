'use strict';

const assert = require('node:assert/strict');
const {choose, signedEnergyCertificate} = require('./nine-direction-graph.cjs');

// Every entry is five times a frequency. The table omits the physical diagonal.
function intersectionRows(doubled, touching, noncyclic) {
  const q = 13*doubled;
  const r = 13*touching;
  const collisionMean = 484 + 60*noncyclic;
  const split = collisionMean - 390 + 6*r;
  const disjointThird = 250 + 40*noncyclic;
  const singletonSecond = 10140 - split - 2*collisionMean;
  const singletonThird = 5200 + 12*q - disjointThird - 3*split;
  const five = 150 + 80*noncyclic;
  const four = 5460 - singletonSecond + singletonThird - 4*five;
  const three = singletonThird - 4*four - 10*five;
  const two = singletonSecond - 3*three - 6*four - 10*five;
  const one = 4095 - two - three - four - five;
  return [
    [0, [98 + 80*noncyclic, 504 - 120*noncyclic, 218, disjointThird, 0, 0]],
    [1, [0, one, two, three, four, five]],
    [3, [0, 0, 0, 130 + split, 1300 - 2*split, split]]
  ];
}

function moment(table, f) {
  return table.reduce((total, cell) => total + cell.count*f(cell.s,cell.h), 0n);
}

// Average counts per fixed first plane, in a pure local-model endpoint.
function windowCounts(g, holes) {
  if (holes === 2) return [
    {m:0,b:0,c:0,windows:2}, {m:1,b:1,c:0,windows:1116},
    {m:2,b:2,c:0,windows:66+240*g}, {m:2,b:0,c:2,windows:120*g},
    {m:2,b:0,c:0,windows:936-360*g}
  ];
  return [
    {m:1, b:1, c:0, windows:1120},
    {m:2, b:1, c:0, windows:128+480*g},
    {m:2, b:0, c:1, windows:240*g},
    {m:2, b:0, c:0, windows:872-720*g}
  ];
}

function checkCorner(d,i,g,holes=0) {
  const denominator = holes === 2 ? 10 : 5;
  const ratio = BigInt(denominator/5);
  const tenths = [[2,-4,2,0,0,0],[0,-3,6,-3,0,0],[0,0,0,1,-2,1]];
  const rows = intersectionRows(d,i,g).map(([h,row],index) =>
    [h,holes === 2 ? row.map((count,s) => 2*count+tenths[index][s]) : row]);
  const table = rows.flatMap(([h,row]) => row.map((count,s) => ({s,h,count:BigInt(count)})));
  assert.ok(table.every(cell => cell.count >= 0n && (cell.count === 0n || cell.h <= cell.s)));
  for (const [j, expected] of [6595,16835,18330,10530+156*d].entries()) {
    assert.equal(moment(table,(s) => choose(s,j)), ratio*BigInt(expected));
  }
  for (const [h, count, total] of [[0,214,338],[1,819,1911],[3,286,1118]]) {
    assert.equal(moment(table,(s,x) => BigInt(x === h)), BigInt(denominator*count));
    assert.equal(moment(table,(s,x) => BigInt(x === h ? s : 0)), BigInt(denominator*total));
  }
  assert.equal(moment(table,(s,h) => BigInt(h*(s-1))), ratio*5n*3588n);
  assert.equal(moment(table,(s,h) => choose(h,2)*BigInt(s-2)), ratio*5n*1638n);
  assert.equal(moment(table,(s,h) => BigInt(h)*choose(s-1,2)), ratio*BigInt(15990+156*i));
  const disjoint = table.filter(x => x.h === 0);
  const second = moment(disjoint,s => choose(s,2));
  const third = moment(disjoint,s => choose(s,3));
  const windows = windowCounts(g,holes);
  assert.ok(windows.every(x => x.windows >= 0 && x.b+x.c <= x.m));
  const windowSum = f => windows.reduce((a,x) => a+x.windows*f(x),0);
  assert.deepEqual([windowSum(()=>1),windowSum(x=>x.m),windowSum(x=>x.b),windowSum(x=>x.c)],
    [2120,3120,1248+480*g,240*g]);
  const E = windowSum(x=>2*x.m*x.m);
  const B = windowSum(x=>2*x.m*x.b);
  const C = windowSum(x=>2*x.m*x.c);
  const J = 2*E+B+C;
  // 120 external centers per plane, 240 disjoint partners per plane.
  assert.equal(second*120n, ratio*5n*BigInt(J));
  assert.equal(third*120n-ratio*5n*BigInt(C), ratio*5n*240n*25n);
  assert.equal(E,10240+4*holes);
  assert.equal(B,2752+1920*g+4*holes);
  assert.equal(C,960*g);
  const support = table.filter(x=>x.count>0n).concat([{s:13,h:13,count:BigInt(denominator)}]);
  return {localDoubled:d,localTouching:i,localNoncyclic:g,denominator,rows,
    disjointPairTotalsFor240Partners:{E,B,C,J,noncollinear:6000},
    signedTwoPoint:signedEnergyCertificate(support)};
}

function integralTriangleBounds() {
  const residual = [];
  for (let m=0; m<=4; m++) {
    assert.equal(Number(choose(m,2)),m-1+(m===0 || m===3 ? 1 : 0)+(m===4 ? 3 : 0));
    const values = [];
    for (let a=0; a<=m; a++) {
      const r = 4*m*m+2*m*a+12-14*m-4*a;
      assert.ok(r === (m-2)*(4*m-6+2*a));
      assert.ok(r>=0);
      values.push(r);
    }
    residual.push(Math.min(...values));
  }
  assert.equal(1463000%3,2);
  assert.deepEqual(residual,[12,0,0,6,20]);
  return {noncoplanarLineTriangleMultiplicity:3,zeroPlusThreeCountModuloThree:1,
    minimumResidualByDegree:residual,globalResidualDivisor:4,globalResidualLowerBound:8};
}

const corners = [[6,6,0],[4,4,1],[4,3,1],[6,4,1]].map(args => checkCorner(...args));
console.log(JSON.stringify({fixedRootPlanes:143,exteriorPlanes:1320,disjointPartners:240,
  exteriorCenters:120,offDiagonalMaximumProjectedIntersection:5,integralTriangleBounds:integralTriangleBounds(),
  corners,integralWindowCorners:[[6,6,0],[4,4,1],[4,3,1],[6,4,1]].map(args=>checkCorner(...args,2))},null,2));
