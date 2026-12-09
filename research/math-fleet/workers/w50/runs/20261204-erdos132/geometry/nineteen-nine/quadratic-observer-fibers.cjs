'use strict';

const {pp} = require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const {field} = require('../../certificates/ten-core-nine/fields/fiber-identities.js');

function area(a, b, c) {
  const diagonal = pp.sub(pp.add(a, b), c);
  return pp.sub(pp.scale(pp.mul(a, b), 4n), pp.mul(diagonal, diagonal));
}

function normNumerator(a, b, c, u, v) {
  const left = pp.add(a, u);
  const right = pp.add(b, v);
  const diagonal = pp.sub(pp.add(a, b), c);
  return pp.add(pp.sub(pp.mul(b, pp.mul(left, left)),
    pp.mul(diagonal, pp.mul(left, right))), pp.mul(a, pp.mul(right, right)));
}

function spokeNumerator(a, b, c, u, v, ra, rb, rc) {
  const diagonal = pp.sub(pp.add(a, b), c);
  const left = pp.sub(pp.scale(pp.mul(b, pp.add(a, u)), 2n),
    pp.mul(diagonal, pp.add(b, v)));
  const right = pp.sub(pp.scale(pp.mul(a, pp.add(b, v)), 2n),
    pp.mul(diagonal, pp.add(a, u)));
  return pp.sub(pp.sub(pp.add(normNumerator(a, b, c, u, v),
    pp.mul(area(a, b, c), ra)), pp.mul(left, pp.sub(pp.add(a, ra), rb))),
    pp.mul(right, pp.sub(pp.add(b, ra), rc)));
}

function run(input = {}) {
  const modulus = (input.polynomial || ['1', '-9', '12']).map(BigInt);
  const palette = (input.palette || [[0, 3], [0, 9], [1, -1], [-1, 8],
    [-3, 27], [0, 11], [3]]).map(row => row.map(BigInt));
  const coreWord = input.coreWord || '000012134314511';
  const paletteScale = input.paletteScale || 3;
  const basisScale = modulus.at(-1);
  if (basisScale <= 0n) throw Error('positive leading coefficient required');
  const K = field(modulus.map(coefficient => String(coefficient) + '/' + String(basisScale)));
  const parameter = K.coefficients(['0', '1']);
  function reduce(polynomial) {
    let value = K.zero;
    for (let i = polynomial.length - 1; i >= 0; i--) {
      value = K.add(K.mul(value, parameter), K.coefficients([String(polynomial[i])]));
    }
    return value;
  }
  const data = Array.from({length: 6}, () => Array.from({length: 6}, () => []));
  let position = 0;
  for (let i = 0; i < 6; i++) {
    for (let j = i + 1; j < 6; j++) data[i][j] = data[j][i] = palette[Number(coreWord[position++])];
  }
  const a = data[0][1], b = data[0][2], c = data[1][2];
  const determinant = area(a, b, c);
  function nonzero(polynomial) {
    const value = reduce(polynomial);
    if (K.isZero(value)) return null;
    const inverse = K.inv(value);
    // The exact field stores powers of L*t. The input modulus is primitive,
    // so its positive leading coefficient is L. The final integer identity
    // independently verifies this conversion.
    const multiplier = inverse.v.map((coefficient, i) => coefficient * basisScale ** BigInt(i));
    const numerator = pp.sub(pp.mul(multiplier, polynomial), [inverse.d]);
    const correction = pp.quotient(numerator, modulus);
    const residual = pp.sub(pp.sub(pp.mul(multiplier, polynomial),
      pp.mul(correction, modulus)), [inverse.d]);
    if (residual.length || !inverse.d) throw Error('invalid nonzero certificate');
    return {polynomial: polynomial.map(String), multiplier: multiplier.map(String),
      correction: correction.map(String), constant: String(inverse.d)};
  }
  const areaCertificate = nonzero(determinant);
  if (!areaCertificate) throw Error('singular anchor triangle');
  const cases = [];
  const survivors = [];
  for (let first = 0; first < 7; first++) {
    for (let second = 0; second < 7; second++) {
      for (let third = 0; third < 7; third++) {
        const triple = [first, second, third];
        const u = pp.sub(palette[first], palette[second]);
        const v = pp.sub(palette[first], palette[third]);
        const normResidual = pp.sub(pp.mul(determinant, palette[first]), normNumerator(a, b, c, u, v));
        const impossibleNorm = nonzero(normResidual);
        if (impossibleNorm) {
          cases.push({triple, kind: 'norm', certificate: impossibleNorm});
          continue;
        }
        const profile = triple.slice();
        let rejected = false;
        for (let pin = 3; pin < 6; pin++) {
          const numerator = spokeNumerator(a, b, c, u, v, data[0][pin], data[1][pin], data[2][pin]);
          const residuals = palette.map(length => pp.sub(numerator, pp.mul(determinant, length)));
          const hits = residuals.map((residual, color) => K.isZero(reduce(residual)) ? color : -1)
            .filter(color => color >= 0);
          if (hits.length > 1) throw Error('palette collision');
          if (!hits.length) {
            cases.push({triple, kind: 'spoke', pin, certificates: residuals.map(nonzero)});
            rejected = true;
            break;
          }
          profile.push(hits[0]);
        }
        if (!rejected) {
          survivors.push(profile.join(''));
          cases.push({triple, kind: 'survivor', profile});
        }
      }
    }
  }
  const counts = {};
  for (const item of cases) counts[item.kind] = (counts[item.kind] || 0) + 1;
  return {schema: 1, coreId: input.coreId || 29, coreWord, polynomial: modulus.map(String),
    palette: palette.map(row => row.map(String)), paletteScale,
    anchor: [0, 1, 2], areaCertificate, cases, counts, survivors,
    status: 'Exact integer Bezout identities checked for all 343 triples. Native Lean emission and compilation pending.'};
}

module.exports = {run, area, normNumerator, spokeNumerator};
