"use strict";

const patterns = [
  ["AABBCC", [0, 1, 2]],
  ["AABCCB", [2, 3, 4]],
  ["ABBACC", [0, 1, 2]],
  ["ABCCBA", [1, 2, 3]],
  ["ABBCCA", null]
];

function dot(a, b) { return a.reduce((v, x, i) => v + x * b[i], 0); }
function cross(a, b) {
  return [a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2],
          a[0]*b[1] - a[1]*b[0]];
}
function normal(rows) {
  for (const a of rows) for (const b of rows) {
    const v = cross(a, b);
    if (v.some(x => x !== 0)) {
      if (rows.some(row => dot(row, v) !== 0)) throw Error("not a plane");
      return v;
    }
  }
  throw Error("expected two independent directions");
}
function sorted(values) { return values.slice().sort((a,b) => a-b).join(","); }
function tupleKey(rows) { return rows.map(row => row.join(",")).sort().join(";"); }

function checkPattern(pattern, firstPlane, weights) {
  const current = [0, 0, 0], directions = [];
  for (let i = 0; i < pattern.length; i++) {
    const column = "ABC".indexOf(pattern[i]);
    current[column] += weights[i];
    directions.push(current.slice());
  }
  let left, right;
  if (firstPlane) {
    const u = normal(directions.filter((_, i) => firstPlane.includes(i)));
    const v = normal(directions.filter((_, i) => !firstPlane.includes(i)));
    const zero = [0, 0, 0];
    left = [zero, u.map((x, i) => x + v[i]), zero];
    right = [u, v, zero];
  } else {
    const [a, b1, b2, c1, c2, alpha] = weights;
    const B = b1 + b2, T = c1 + c2, k = [0, 1, 3];
    left = k.map((_, i) => [
      T * B * k[(i + 1) % 3], -a * T * k[(i + 1) % 3], alpha * B * k[i]
    ]);
    right = left.map((x, i) => [x[0], x[1], left[(i + 2) % 3][2]]);
  }
  if (tupleKey(left) === tupleKey(right)) throw Error("identical triples");
  for (const d of directions) {
    if (sorted(left.map(x => dot(x,d))) !== sorted(right.map(x => dot(x,d)))) {
      throw Error("unequal projections: " + JSON.stringify({pattern,weights,d}));
    }
  }
}
function verify() {
  let templateTests = 0;
  for (const [pattern, group] of patterns) {
    for (let code = 0; code < 3 ** 6; code++) {
      let state = code;
      const w = Array.from({length:6}, () => {
        const x = 1 + state % 3;
        state = Math.floor(state / 3);
        return x;
      });
      checkPattern(pattern, group, w);
      templateTests++;
    }
  }
  const values = [];
  for (let m=0; m<10; m++) for (let n=0; n<10; n++) {
    const indices = [4*m, 4*(m+n)+1, 4*(m+2*n)+2, 4*(3*m+2*n)+3];
    values.push(indices.reduce((acc, e) => acc + (4n ** BigInt(e)), 0n));
  }
  const sums = new Set();
  for (let i=0; i<values.length; i++) for (let j=i; j<values.length; j++) {
    for (let k=j; k<values.length; k++) {
      const value = values[i] + values[j] + values[k];
      if (sums.has(value)) throw Error("explicit language triple collision");
      sums.add(value);
    }
  }
  return {noncrossing_templates:patterns.map(x=>x[0]),
          positive_endpoint_weights_per_step:[1,2,3],
          projection_switching_cases:templateTests,
          lower_example_parameter_box:[10,10], lower_example_rows:values.length,
          lower_example_distinct_triples:sums.size};
}
if (typeof require !== "undefined" && require.main === module)
  console.log(JSON.stringify(verify(), null, 2));
