import { realCyclotomic } from "./polygon-shared.mjs";

const field = realCyclotomic(7);
const { add, sub, mul, ct } = field;
const square = x => mul(x, x);
const opposite = x => sub([], x);
const old = Array.from({length: 7}, (_, i) => sub([2], ct(i + 1)));
const cosineSquares = [1, 3, 5].map(j => add([2], ct(j)));

// Coefficients are stored in ascending order of the variable y = b^2.
function offsetFactors(i) {
  const a = old[i];
  const d = sub(a, [1]);
  const hitsOld = old.flatMap((l, j) => i === j ? [] : [[opposite(l), a]]);
  const hitsAxial = cosineSquares.map(c => [[1], sub(mul([-2], d), c), square(d)]);
  return [...hitsOld, [[-1], d], ...hitsAxial];
}

function resultant(f, g) {
  if (f.length > g.length) return resultant(g, f);
  const [c, b, a] = f;
  const [h, e, d] = g;
  if (g.length === 2) return sub(mul(b, h), mul(c, e));
  if (f.length === 2)
    return add(sub(mul(d, square(c)), mul(e, mul(c, b))), mul(h, square(b)));
  return sub(square(sub(mul(a, h), mul(c, d))),
             mul(sub(mul(a, e), mul(b, d)), sub(mul(b, h), mul(c, e))));
}

// Since the real cubic is monic, multiplication by x acts on a free Z-module.
// Its norm detects a nonzero element independently of its chosen real embedding.
function norm(x) {
  const [a=0, b=0, c=0] = x;
  const d=a+2*c, e=2*b+c, f=b+c, g=a+b+3*c;
  const adj = [d*g-e*f, e*c-b*g, b*f-d*c];
  const prod = mul(x, adj);
  if (prod.length !== 1 || !Number.isSafeInteger(prod[0]))
    throw Error("zero norm or invalid multiplication-adjugate certificate");
  return prod[0];
}

const factors = old.map((_, i) => offsetFactors(i));
const degreePairs = {};
const offsetPairs = [];
for (let j = 1; j < 7; j++) {
  for (let i = 0; i < j; i++) {
    let normMin = Infinity, normMax = 0, count = 0;
    for (const f of factors[i]) for (const g of factors[j]) {
      const n = Math.abs(norm(resultant(f,g)));
      normMin = Math.min(normMin, n);
      normMax = Math.max(normMax, n);
      count++;
      const key = [f.length-1, g.length-1].sort().join(",");
      degreePairs[key] = (degreePairs[key] ?? 0) + 1;
    }
    offsetPairs.push({offsets: [i+1, j+1], count, normMin, normMax});
  }
}
console.log(JSON.stringify({
  definingPolynomial: field.P, oldChordCoefficients: old,
  halfCosineSquares: cosineSquares, checks: offsetPairs.reduce((a,b)=>a+b.count,0),
  degreePairs, offsetPairs
}, null, 2));
