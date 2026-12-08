// Exact finite coefficient argument for the remaining Erickson target slab.
// The two independent coefficient evaluations are from W842 balanced-slots-512.mjs
// at b53a3983bf8eca883b5639507a13f400762225f9. The common oversampling
// constant, rational weight, joint expectation and budget below are changed.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
const ratio=482, extra=80;

const chooseSix = [1n, 6n, 15n, 20n, 15n, 6n, 1n];
const chooseSeven = [1n, 7n, 21n, 35n, 35n, 21n, 7n, 1n];

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function minimumOrder(S) {
  const cap = ratio * ((S - 2) * (S - 3) / 2 + 3);
  const threshold = q => (4 * q - 1) * (4 * q - 2) / 2 + 2;
  let q = Math.floor(Math.sqrt(2 * cap) / 4);
  while (threshold(q + 1) < cap) q++;
  while (threshold(q) >= cap) q--;
  assert.ok(threshold(q) < cap && threshold(q + 1) >= cap);
  return q;
}

// Return n! times the degree-n coefficient of the occupancy polynomial
// evaluated at QX. A nonempty selection at a label carries weight P/Q.
function mixedRecurrence(n, q, P, Q) {
  function scaledLabel(choices) {
    return choices.map((count, j) => j === 0 ? 1n : count * P * Q ** BigInt(j - 1));
  }
  const six = scaledLabel(chooseSix), seven = scaledLabel(chooseSeven);
  const product = Array(14).fill(0n), derivative = Array(14).fill(0n);
  for (let i = 0; i < six.length; i++) {
    for (let j = 0; j < seven.length; j++) {
      const value = six[i] * seven[j];
      product[i + j] += value;
      derivative[i + j] += BigInt((q - extra) * i + extra * j) * value;
    }
  }
  const coefficients = [1n];
  for (let k = 1; k <= n; k++) {
    let sum = 0n, falling = 1n;
    for (let j = 1; j <= Math.min(13, k); j++) {
      sum += (derivative[j] - BigInt(k - j) * product[j]) * falling * coefficients[k - j];
      falling *= BigInt(k - j);
    }
    coefficients.push(sum);
  }
  return coefficients[n];
}

// A separate product expansion computes the two label populations first.
function convolvedRecurrence(n, q, P, Q) {
  function population(choices, copies) {
    const degree = choices.length - 1, coefficients = [1n];
    for (let k = 1; k <= Math.min(n, degree * copies); k++) {
      let sum = 0n, factor = 1n;
      for (let j = 1; j <= Math.min(degree, k); j++) {
        sum += BigInt((copies + 1) * j - k) * choices[j] * factor * coefficients[k - j];
        factor *= BigInt(k - j) * Q;
      }
      coefficients.push(P * sum);
    }
    return coefficients;
  }
  const six = population(chooseSix, q - extra), seven = population(chooseSeven, extra);
  let sum = 0n, choose = 1n;
  for (let j = 0; j < seven.length; j++) {
    sum += choose * (six[n - j] ?? 0n) * seven[j];
    choose = choose * BigInt(n - j) / BigInt(j + 1);
  }
  return sum;
}


function check(S, coefficient) {
  const q=minimumOrder(S), r=Math.ceil(S/2), M=6*q+extra;
  assert.ok(q>extra+r && 3*q>10*extra+9*r);
  let P=96n*15625n*BigInt(S),Q=100n*102024n*BigInt(4*q-S);
  const divisor=gcd(P,Q);
  P/=divisor;
  Q/=divisor;
  assert.ok(0n<P && P<Q);
  const H=coefficient(r,q,P,Q);
  assert.ok(H>0n);
  let factorial=1n, falling=1n;
  for (let j=0;j<r;j++) {
    factorial*=BigInt(j+1);
    falling*=BigInt(M-j);
  }
  const denseNum=H**4n;
  const denseDen=factorial*falling**3n*P**BigInt(S)*Q**BigInt(4*r-S);
  const pairNum=2n*BigInt(30*q+12*extra)**2n;
  const pairDen=BigInt(M)*BigInt(M-1);
  const denominator=denseDen*pairDen;
  const allowance=BigInt(extra-2)*denominator;
  const expense=denseNum*pairDen+pairNum*denseDen;
  assert.ok(expense<allowance,`obstruction bound at S=${S}`);
  return {q,H,slack:Number(1000000n*(allowance-expense)/denominator)};
}

const output=[];
let minimumSlack=Infinity, minimumAt=0;
const hash=createHash("sha256");
for(let S=76;S<=992;S++) {
  const a=check(S,mixedRecurrence);
  const b=check(S,convolvedRecurrence);
  assert.equal(a.H,b.H);
  assert.equal(a.slack,b.slack);
  hash.update(`${S},${a.q},${a.H}\n`);
  if(a.slack<minimumSlack) { minimumSlack=a.slack; minimumAt=S; }
  output.push([S,a.q,a.slack]);
}
console.log(JSON.stringify({ratio,extra,weightNumeratorMultiplier:96,weightDenominatorMultiplier:100,
  firstS:76,lastS:992,cases:output.length,firstOrder:output[0][1],lastOrder:output.at(-1)[1],
  minimumSlackMillionths:minimumSlack,minimumAt,coefficientSha256:hash.digest("hex"),
  rowsSha256:createHash("sha256").update(JSON.stringify(output)).digest("hex")},null,2));
