#!/usr/bin/env node
"use strict";
const assert = require("node:assert/strict");

function feasibleParameters() {
  const v = 133, rows = [];
  for (let rays = 3; rays <= 33; rays += 6) {
    const degree = 2 * rays, solutions = [];
    for (let lambda = 0; lambda <= degree - 2; lambda++) {
      for (let mu = 1; mu < degree; mu++) {
        if (degree * (degree - 1 - lambda) !== (v - 1 - degree) * mu) continue;
        const difference = lambda - mu;
        const discriminant = difference * difference + 4 * (degree - mu);
        let root = 0;
        while ((root + 1) * (root + 1) <= discriminant) root++;
        const traceNumerator = 2 * degree + (v - 1) * difference;
        let multiplicity;
        if (root * root !== discriminant) {
          if (traceNumerator !== 0) continue;
          multiplicity = (v - 1) / 2;
        } else {
          const numerator = (v - 1) * root - traceNumerator;
          if (numerator % (2 * root) !== 0) continue;
          multiplicity = numerator / (2 * root);
        }
        if (multiplicity <= 0 || multiplicity >= v - 1) continue;
        solutions.push({lambda, mu, discriminant, multiplicity});
      }
    }
    rows.push({rays, degree, solutions});
  }
  return rows;
}

const result = feasibleParameters();
assert.deepEqual(result.flatMap(r => r.solutions.map(s => [r.degree,s.lambda,s.mu,s.discriminant,s.multiplicity])), [[66,32,33,133,66]]);
console.log(JSON.stringify(result,null,2));
