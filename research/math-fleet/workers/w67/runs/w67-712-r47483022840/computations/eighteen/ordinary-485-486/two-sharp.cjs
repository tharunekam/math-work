'use strict';
const fs = require('node:fs');
const path = require('node:path');
const coordinates = [0, 1, 2];

function add(a, b) {
  return a.map((value, k) => value + b[k]);
}
function subtract(a, b) {
  return a.map((value, k) => value - b[k]);
}
function unit(i) {
  return coordinates.map(k => BigInt(k === i));
}

function certificate(key) {
  const [D, E, codegree, out1, out2, in1, in2, direction] = key.slice(0, 8).map(BigInt);
  const forward = BigInt(direction === 1n);
  const backward = BigInt(direction === -1n);
  const others = 108n - out1 - out2 - in1 - in2 + forward + backward;
  function deficit([x, y, z]) {
    const ordinary = (485n - D - E + codegree) * z**3n +
      (D - codegree) * x*z*z + (E - codegree) * y*z*z + codegree * x*y*z;
    const arcs = others*z**3n + (out1-forward)*x*x*z + (out2-backward)*y*y*z +
      (in1-backward)*x*z*z + (in2-forward)*y*z*z + forward*x*x*y + backward*x*y*y;
    return 5n*(x+y+16n*z)**3n - 54n*ordinary - 27n*arcs;
  }
  // Six times the symmetric trilinear form of the homogeneous cubic.
  function polar(a, b, c) {
    return deficit(add(add(a,b),c)) - deficit(add(a,b)) - deficit(add(a,c)) -
      deficit(add(b,c)) + deficit(a) + deficit(b) + deficit(c);
  }
  function bernstein(v) {
    for (let i = 0; i < 3; i++)
      for (let j = i; j < 3; j++)
        for (let k = j; k < 3; k++)
          if (polar(v[i], v[j], v[k]) < 0n) return false;
    return true;
  }
  function convexLowerBound(v) {
    const fixed = coordinates.find(i => v[0][i] === v[1][i] && v[1][i] === v[2][i]);
    const [e, f] = coordinates.filter(i => i !== fixed).map(unit);
    const convex = v.every(p => {
      const a = polar(p,e,e), b = polar(p,e,f), c = polar(p,f,f);
      return a >= 0n && c >= 0n && a*c >= b*b;
    });
    return convex && v.some(p => v.every(q => 2n*deficit(p) + polar(p,p,subtract(q,p)) >= 0n));
  }
  const result = { bernstein: 0, convex: 0, cells: 0, depth: 0 };
  function visit(v, depth) {
    result.cells++;
    result.depth = Math.max(result.depth, depth);
    if (bernstein(v)) { result.bernstein++; return; }
    if (convexLowerBound(v)) { result.convex++; return; }
    if (depth === 9) throw Error('unproved cell at ' + key);
    const [a,b,c] = v, ab = add(a,b), ac = add(a,c), bc = add(b,c);
    for (const child of [[add(a,a),ab,ac],[ab,add(b,b),bc],[ac,bc,add(c,c)],[ab,ac,bc]])
      visit(child, depth + 1);
  }
  for (const smallest of coordinates)
    for (const largest of coordinates)
      if (smallest !== largest)
        visit([[1n,1n,1n], coordinates.map(i => BigInt(i !== smallest)), unit(largest)], 0);
  return result;
}

function verify(data) {
  const lines = data.trim().split('\n').slice(1);
  const total = { keys: lines.length, markedPairs: 0, bernstein: 0, convex: 0, cells: 0, depth: 0 };
  for (const line of lines) {
    const values = line.trim().split(/\s+/).map(Number);
    if (values.length !== 9 || values.some(x => !Number.isSafeInteger(x))) throw Error('malformed polynomial row');
    const part = certificate(values);
    total.markedPairs += values[8];
    for (const field of ['bernstein','convex','cells']) total[field] += part[field];
    total.depth = Math.max(total.depth, part.depth);
  }
  if (total.keys !== 735 || total.markedPairs !== 5032323) throw Error('incomplete form roster');
  return total;
}
if (require.main === module)
  console.log(JSON.stringify(verify(fs.readFileSync(path.join(__dirname,'two-sharp.tsv'),'utf8')), null, 2));
module.exports = {verify};
