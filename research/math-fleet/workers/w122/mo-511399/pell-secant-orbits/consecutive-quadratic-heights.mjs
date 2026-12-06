// Coefficients of polynomials in a are stored in ascending order.
const zero = [0n];
function trim(p) {
  while (p.length > 1 && p[p.length - 1] === 0n) p.pop();
  return p;
}
function add(p, q) {
  return trim(Array.from({length: Math.max(p.length, q.length)},
    (_, i) => (p[i] || 0n) + (q[i] || 0n)));
}
const negate = p => p.map(x => -x);
const subtract = (p, q) => add(p, negate(q));
const scale = (p, n) => p.map(x => BigInt(n)*x);
function multiply(p, q) {
  const result = Array(p.length+q.length-1).fill(0n);
  for (let i = 0; i < p.length; i++)
    for (let j = 0; j < q.length; j++) result[i+j] += p[i]*q[j];
  return trim(result);
}
// Each entry in a Z-polynomial is itself a polynomial in a.
function multiplyInZ(p, q) {
  const result = Array.from({length: p.length+q.length-1}, () => [0n]);
  for (let i = 0; i < p.length; i++)
    for (let j = 0; j < q.length; j++) {
      result[i+j] = add(result[i+j], multiply(p[i], q[j]));
    }
  return result;
}
function translateByOne(p) {
  let result = zero;
  for (let i = p.length-1; i >= 0; i--)
    result = add(multiply(result, [1n,1n]), [p[i]]);
  return result;
}

const a = [0n,1n], b = [1n,1n], d = multiply(a,b);
const checks = [];
for (const plus of [true,false]) {
  const k = plus ? a : b, j = plus ? negate(a) : b;
  const atZero = [negate(b), negate(a), plus ? d : negate(d)];
  const atMinusOne = [negate(b), negate(a),
    plus ? multiply(a,a) : negate(multiply(b,b))];
  for (const [i,q] of atZero.entries()) for (const [l,w] of atMinusOne.entries()) {
    const u = subtract(q,w);
    if (u.every(x => x === 0n)) continue;
    // d*x = q + u*Z. Clear denominators in all three factors.
    const first = [add(d,multiply(a,q)), multiply(a,u)];
    const second = [add(d,multiply(b,q)), multiply(b,u)];
    const third = [add(multiply(k,d),multiply(j,q)), add(q,multiply(j,u)), u];
    const F = multiplyInZ(multiplyInZ(first,second),third);
    const valueAtMinusOne = F.reduce((s,c,i) => add(s,scale(c,i%2 ? -1 : 1)),zero);
    if (F[0].some(x => x !== 0n) || valueAtMinusOne.some(x => x !== 0n))
      throw Error('Missing endpoint root');
    // F = Z(Z+1)(F[4] Z^2 + (F[3]-F[4]) Z + F[1]).
    const middle = subtract(F[3],F[4]);
    const discriminant = subtract(multiply(middle,middle),scale(multiply(F[4],F[1]),4));
    const shifted = translateByOne(discriminant);
    const nonzero = shifted.filter(x => x !== 0n);
    if (!nonzero.length || nonzero.some(x => (x > 0n) !== (nonzero[0] > 0n)))
      throw Error('Discriminant sign at a > 1');
    if (shifted[0] === 0n && u.reduce((s,v) => s+v,0n) !== 0n)
      throw Error('Nonconstant exceptional height at a = 1');
    checks.push({pencil: plus ? 'plus' : 'minus', atZero: i, atMinusOne: l,
      degree: discriminant.length-1, sign: nonzero[0] > 0n ? 1 : -1,
      vanishingOrderAtOne: shifted.findIndex(x => x !== 0n)});
  }
}
if (checks.length !== 14) throw Error('Missing endpoint pair');
console.log(JSON.stringify(checks));
