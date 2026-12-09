'use strict';
const {mixedRows} = require('./ten-core-seven-to-nineteen-nine.cjs');
const certificate = require('./primary-ten-leaf198-h253-certificate.json');

function run() {
  const rows = mixedRows([...certificate.word].map(Number),6,true);
  if (rows.length !== 55 || rows.some(row => row.length !== 120)) {
    throw Error('Unexpected six-pin Gram system');
  }
  const triples = [];
  for (let a = 1; a < 6; a++) for (let b = a+1; b < 6; b++) {
    for (let c = b+1; c < 6; c++) triples.push([a,b,c]);
  }
  const descriptors = [];
  for (let a = 0; a < triples.length; a++) for (let b = 0; b <= a; b++) {
    descriptors.push({row:triples[a],column:triples[b]});
  }
  if (JSON.stringify(descriptors) !== JSON.stringify(certificate.minors)) {
    throw Error('Mixed minor indexing changed');
  }
  const coefficients = certificate.multipliers.map(BigInt);
  const denominator = BigInt(certificate.denominator);
  for (let monomial = 0; monomial < 120; monomial++) {
    const value = coefficients.reduce((sum,c,i) => sum+c*BigInt(rows[i][monomial]),0n);
    if (value !== denominator*BigInt(certificate.positivePolynomial[monomial])) {
      throw Error('Gram combination identity failed');
    }
  }
  const monomials = [];
  for (let a = 0; a < 8; a++) for (let b = a; b < 8; b++) {
    for (let c = b; c < 8; c++) monomials.push([a,b,c]);
  }
  const expected = monomials.map(([a,b,c]) => Number(a === 2 && c === 7 && (b === 6 || b === 7)));
  if (denominator !== 2n ||
      JSON.stringify(certificate.positivePolynomial) !== JSON.stringify(expected)) {
    throw Error('Positive factorization mismatch');
  }
  return {rows:55,monomials:120,nonzeroMultipliers:coefficients.filter(c => c !== 0n).length,
    factorization:'2*g2*g7*(g6+g7)',identityVerified:true};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
