"use strict";

function check(condition, message) {
  if (!condition) throw Error(message);
}

function digits(value, base, count) {
  return Array.from({length: count}, () => {
    const digit = value % base;
    value = Math.floor(value / base);
    return digit;
  });
}

const charts = Array.from({length: 16}, (_, labels) => {
  const [u, v, w, z] = digits(labels, 2, 4);
  // Cyclic edge order around u-w-v-z-u; slots 0,2 belong to axis i.
  return [2*u+w, 2*v+w, 2*v+z, 2*u+z];
});

function kernelTests() {
  const fractional = Array.from({length: 81}, (_, i) => digits(i, 3, 4));
  let fractionalPairs = 0;
  for (const a of fractional) for (const b of fractional) {
    // Entries are scaled by two. Common-kernel integrals are scaled by 16.
    const common = a.reduce((s, x, k) => s+x*b[k], 0);
    let hit = 0;
    for (const [x,y,z,t] of charts) hit += a[x]*b[y]*a[z]*b[t];
    check(hit * 256 >= common**4, "fractional rectangle Jensen");
    fractionalPairs++;
  }
  const binary = Array.from({length:16}, (_, i) => digits(i,2,4));
  const size = binary.map(t => t.reduce((a,b) => a+b));
  const rectangles = binary.map(a => binary.map(b => {
    let hit = 0;
    for (const [x,y,z,t] of charts) hit += a[x]*b[y]*a[z]*b[t];
    return hit;
  }));
  const byDimension = {};
  for (let n=2;n<=4;n++) {
    const power = BigInt(16*n*(n-1))**4n;
    for (let code=0;code<16**n;code++) {
      const row = digits(code,16,n);
      const d = row.reduce((s,k) => s+size[k],0);
      let hits = 0;
      for (let i=0;i<n;i++) for (let j=0;j<n;j++) {
        if (i!==j) hits += rectangles[row[i]][row[j]];
      }
      const numerator = BigInt(Math.max(0,d*d-4*d));
      check(BigInt(hits)*power >= BigInt(16*n*(n-1))*numerator**4n,
        "without-replacement full-square bound");
    }
    byDimension[n] = 16**n;
  }
  return {fractionalPairs, binaryAxisTuples:byDimension};
}

function squareTests() {
  const rules = Array.from({length:256}, (_,i) => digits(i,4,4));
  const weights = Array.from({length:16}, (_,i) => digits(i,2,4).reduce((a,b)=>a+b));
  const classes = [[0], [1,2,4,8], [3,6,9,12], [5,10], [7,11,13,14]];
  let chartPairs=0, orientedEvaluations=0, classChecks=0;
  for (const a of rules) for (const b of rules) {
    // A two-bit truth table records acceptance at inputs zero and one.
    let addCells=0, zeroCells=0, oneCells=0;
    for (const z of [...a,...b]) {
      addCells += z & 1;
      zeroCells += +(z===0);
      oneCells += +(z===3);
    }
    const rows = charts.map(([x,y,z,t]) => [a[x],b[y],a[z],b[t]]);
    chartPairs++;
    for (const orbit of classes) {
      let full=0, empty=0, occupied=0, edits=0;
      for (const input of orbit) for (const tables of rows) {
        let output=0;
        for (let j=0;j<4;j++) output |= ((tables[j] >> ((input>>j)&1))&1)<<j;
        full += +(output===15);
        empty += +(output===0);
        occupied += weights[output];
        edits += weights[input^output];
        orientedEvaluations++;
      }
      const N=16*orbit.length, w=weights[orbit[0]], v=+(w===0);
      // d = 2(1-p)a+p-p': d and p' have denominator 4N, a denominator 8.
      check(4*(edits+occupied-N*w)===N*(4-w)*addCells,"Hamming accounting");
      const cap = Math.max(4*v,Math.abs(w-2+2*v));
      check(4*(empty-full) <= N*(2*zeroCells+cap),"complemented pattern difference");
      check(4*occupied <= N*(8+4*Math.abs(w-2)+oneCells-zeroCells),
        "constant table density loss");
      if (v) {
        const expected = BigInt(Math.max(0,addCells*addCells-4*addCells));
        check(BigInt(full)*32n**4n >= BigInt(N)*expected**4n,"empty-input full bound");
      }
      const c1 = BigInt(Math.max(0,oneCells*oneCells-4*oneCells));
      check(BigInt(full)*32n**4n >= BigInt(N)*c1**4n,"unconditional constant-one bound");
      classChecks++;
    }
  }
  return {chartPairs,orientedEvaluations,classChecks};
}

function sharpFiniteFloor() {
  // Opposite i-edges give 2i = u+v+w+z = 2j when the other two are j-edges.
  const cases = [];
  for (let n=3;n<=15;n+=2) {
    let fullMixed=0, orderedCharts=0;
    for (let u=0;u<n;u++) for (let v=0;v<n;v++) {
      for (let w=0;w<n;w++) for (let z=0;z<n;z++) {
        const i=(u+w)%n, j=(v+w)%n;
        if (i!==j && (v+z)%n===i && (u+z)%n===j) fullMixed++;
        orderedCharts++;
      }
    }
    check(fullMixed===0,"cyclic labels yield no mixed full square");
    cases.push({n,orderedCharts,fullMixed});
  }
  return cases;
}

console.log(JSON.stringify({kernels:kernelTests(),oneBitRules:squareTests(),sharpFloor:sharpFiniteFloor()},null,2));
