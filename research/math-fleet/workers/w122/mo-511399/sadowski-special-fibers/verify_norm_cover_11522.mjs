import { support, solve, checkAll } from '../projective-grids/complete-three-fibers.mjs';

const coefficients = [699, 1028, 103787];
const classes = support(coefficients, [233]);
if (classes.length !== 8) throw Error('Incomplete square-class coverage');
const reorder = new Set(['1,34253,34253','7,719313,102759','799,141,51','799,4829673,1746903','5593,11269237,582301']);
const rows = [];
let pairs = 0;
let largestExponent = 0;
const marks = new Set();

for (const signature of classes) {
  const indices = reorder.has(signature.join(',')) ? [1, 0, 2] : [0, 1, 2];
  const model = indices.map(i => coefficients[i]);
  const classesInOrder = indices.map(i => signature[i]);
  const [a,b,c] = model;
  if (!(b < c && c*Math.abs(b-a) < b*Math.abs(c-a) && c*(2*a*b+a+b) < 2*b*(2*a*c+a+c))) {
    throw Error('The positive linear form requires a different coordinate order');
  }
  const row = solve(model, classesInOrder, true);
  const checked = checkAll(model, [row], [classesInOrder]);
  for (const x of checked.marks) marks.add(x);
  pairs += checked.pairs;
  largestExponent = Math.max(largestExponent, checked.max_index);
  rows.push({signature, model, pairs:checked.pairs, max_index:checked.max_index});
}

const squareWitnesses = [...marks].sort((a,b) => a-b).map(x => {
  const n = coefficients.reduce((f,t) => f*(1n+BigInt(t)*BigInt(x)), 1n);
  let y = BigInt(Math.round(Math.sqrt(Number(n))));
  if (y*y !== n) throw Error('Invalid square witness');
  return [x, Number(y)];
});
if (pairs !== 676 || largestExponent !== 20 || JSON.stringify(squareWitnesses) !== '[[1,273420],[8,6180265]]') {
  throw Error('Census proof receipt changed');
}
console.log(JSON.stringify({method:'effective-pell-orbits',abc:coefficients,classes:rows,orbit_pairs:pairs,marks:squareWitnesses}));
