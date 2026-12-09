'use strict';

const primeKeys = [2, 3, 5, 7, 11, 13, 17, 19];

function integerGcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

function monomials(colors) {
  const list = [];
  for (let a = 0; a < colors; a++) {
    for (let b = a; b < colors; b++) {
      for (let c = b; c < colors; c++) list.push([a, b, c]);
    }
  }
  return list;
}

function gramRows(word, sites, colors) {
  const labels = Array.from(word, Number);
  if (labels.length !== sites * (sites - 1) / 2) throw Error('wrong word length');
  if (sites < 4 || sites > 16 || colors < 1 || colors > 8) throw Error('unsupported shape');
  if (labels.some(x => !Number.isInteger(x) || x < 0 || x >= colors)) throw Error('invalid color');
  const distances = Array.from({length: sites}, () => Array(sites).fill(-1));
  let next = 0;
  for (let i = 0; i < sites; i++) {
    for (let j = i + 1; j < sites; j++) distances[i][j] = distances[j][i] = labels[next++];
  }
  const terms = monomials(colors);
  const positions = new Map(terms.map((term, i) => [term.join(','), i]));
  const products = Array.from({length: colors}, (_, a) =>
    Array.from({length: colors}, (_, b) =>
      Array.from({length: colors}, (_, c) =>
        positions.get([a, b, c].sort((x, y) => x - y).join(',')))));
  const entries = distances.map((row, i) => row.map((color, j) => {
    const result = Array(colors).fill(0);
    if (distances[0][i] >= 0) result[distances[0][i]]++;
    if (distances[0][j] >= 0) result[distances[0][j]]++;
    if (color >= 0) result[color]--;
    return result;
  }));
  const triples = [];
  for (let a = 1; a < sites; a++) {
    for (let b = a + 1; b < sites; b++) {
      for (let c = b + 1; c < sites; c++) triples.push([a, b, c]);
    }
  }
  const permutations = [
    [0, 1, 2, 1], [1, 2, 0, 1], [2, 0, 1, 1],
    [0, 2, 1, -1], [2, 1, 0, -1], [1, 0, 2, -1]
  ];
  const rows = [];
  const seen = new Set();
  for (let i = 0; i < triples.length; i++) {
    for (let j = 0; j <= i; j++) {
      const rowPins = triples[i];
      const columnPins = triples[j];
      const coefficients = Array(terms.length).fill(0);
      for (const [u, v, w, sign] of permutations) {
        const left = entries[rowPins[0]][columnPins[u]];
        const middle = entries[rowPins[1]][columnPins[v]];
        const right = entries[rowPins[2]][columnPins[w]];
        for (let a = 0; a < colors; a++) if (left[a]) {
          for (let b = 0; b < colors; b++) if (middle[b]) {
            for (let c = 0; c < colors; c++) if (right[c]) {
              coefficients[products[a][b][c]] += sign * left[a] * middle[b] * right[c];
            }
          }
        }
      }
      if (!coefficients.some(Boolean)) continue;
      const key = coefficients.join(',');
      if (seen.has(key)) continue;
      seen.add(key);
      rows.push({base: 0, rows: rowPins, columns: columnPins, coefficients});
    }
  }
  return {word: labels, sites, colors, monomials: terms, rows};
}

function modularBasis(rows, prime = 1009) {
  const size = rows[0].coefficients.length;
  const basis = Array(size).fill(null);
  const inverse = new Uint16Array(prime);
  inverse[1] = 1;
  for (let i = 2; i < prime; i++) {
    inverse[i] = (prime - Math.floor(prime / i) * inverse[prime % i] % prime) % prime;
  }
  const selected = [];
  const pivots = [];
  rows.forEach((item, index) => {
    const row = Uint16Array.from(item.coefficients, x => (x % prime + prime) % prime);
    for (let i = 0; i < size; i++) {
      if (!row[i]) continue;
      if (!basis[i]) {
        const scale = inverse[row[i]];
        for (let j = i; j < size; j++) row[j] = row[j] * scale % prime;
        basis[i] = row;
        selected.push(index);
        pivots.push(i);
        return;
      }
      const scale = row[i];
      for (let j = i; j < size; j++) {
        row[j] = (row[j] + prime * prime - scale * basis[i][j]) % prime;
      }
    }
  });
  function contains(coefficients) {
    const row = Uint16Array.from(coefficients, x => (x % prime + prime) % prime);
    for (let i = 0; i < size; i++) {
      if (!row[i]) continue;
      if (!basis[i]) return false;
      const scale = row[i];
      for (let j = i; j < size; j++) {
        row[j] = (row[j] + prime * prime - scale * basis[i][j]) % prime;
      }
    }
    return true;
  }
  return {prime, selected, pivots, contains};
}

function fraction(numerator, denominator = 1n) {
  if (!denominator) throw Error('zero denominator');
  const divisor = integerGcd(numerator, denominator) * (denominator < 0n ? -1n : 1n);
  return [numerator / divisor, denominator / divisor];
}

function solveIntegerSystem(matrix, values) {
  const size = matrix.length;
  const rows = matrix.map((row, i) => [...row.map(BigInt), BigInt(values[i])]);
  let previous = 1n;
  for (let column = 0; column < size - 1; column++) {
    const pivotRow = rows.findIndex((row, i) => i >= column && row[column] !== 0n);
    if (pivotRow < 0) throw Error('singular selected matrix');
    [rows[column], rows[pivotRow]] = [rows[pivotRow], rows[column]];
    const pivot = rows[column][column];
    for (let i = column + 1; i < size; i++) {
      for (let j = column + 1; j <= size; j++) {
        const value = rows[i][j] * pivot - rows[i][column] * rows[column][j];
        if (value % previous) throw Error('inexact Bareiss division');
        rows[i][j] = value / previous;
      }
      rows[i][column] = 0n;
    }
    previous = pivot;
  }
  const solution = Array(size);
  for (let i = size - 1; i >= 0; i--) {
    let [numerator, denominator] = [rows[i][size], 1n];
    for (let j = i + 1; j < size; j++) {
      const [a, b] = solution[j];
      [numerator, denominator] = fraction(
        numerator * b - denominator * rows[i][j] * a, denominator * b);
    }
    solution[i] = fraction(numerator, denominator * rows[i][i]);
  }
  let denominator = 1n;
  for (const [, d] of solution) denominator = denominator / integerGcd(denominator, d) * d;
  return {scale: denominator, coefficients: solution.map(([n, d]) => n * (denominator / d))};
}

function factorCoefficients(factor, colors) {
  const coefficients = Array(colors).fill(0);
  coefficients[factor[0]]++;
  if (factor[1]) coefficients[factor[1] - 1]--;
  return coefficients;
}

function cubicProduct(factors, colors, terms) {
  if (factors.length !== 3) throw Error('three factors required');
  const forms = factors.map(factor => factorCoefficients(factor, colors));
  const positions = new Map(terms.map((term, i) => [term.join(','), i]));
  const result = Array(terms.length).fill(0);
  for (let a = 0; a < colors; a++) if (forms[0][a]) {
    for (let b = 0; b < colors; b++) if (forms[1][b]) {
      for (let c = 0; c < colors; c++) if (forms[2][c]) {
        const key = [a, b, c].sort((x, y) => x - y).join(',');
        result[positions.get(key)] += forms[0][a] * forms[1][b] * forms[2][c];
      }
    }
  }
  return result;
}

function exactCertificate(data, modular, factors) {
  const target = cubicProduct(factors, data.colors, data.monomials);
  if (!modular.contains(target)) return null;
  const matrix = modular.pivots.map(column =>
    modular.selected.map(index => data.rows[index].coefficients[column]));
  const right = modular.pivots.map(column => target[column]);
  const witness = solveIntegerSystem(matrix, right);
  const terms = [];
  modular.selected.forEach((index, i) => {
    if (witness.coefficients[i]) {
      const row = data.rows[index];
      terms.push({base: row.base, rows: row.rows, columns: row.columns,
        coefficient: String(witness.coefficients[i])});
    }
  });
  const certificate = {sites: data.sites, colors: data.colors, word: data.word.join(''),
    scale: String(witness.scale), factors, terms,
    discovery: {prime: modular.prime, modularRank: modular.selected.length}};
  return verifyCertificate(certificate) ? certificate : null;
}

function verifyCertificate(certificate) {
  if (!Array.isArray(certificate.factors) || certificate.factors.length !== 3) return false;
  if (certificate.factors.some(([a, b]) => !Number.isInteger(a) || !Number.isInteger(b) ||
      a < 0 || a >= certificate.colors || b < 0 || b > certificate.colors || b === a + 1)) {
    return false;
  }
  const data = gramRows(certificate.word, certificate.sites, certificate.colors);
  const lookup = new Map(data.rows.map(row =>
    [JSON.stringify([row.base, row.rows, row.columns]), row.coefficients]));
  const target = cubicProduct(certificate.factors, data.colors, data.monomials)
    .map(x => BigInt(x) * BigInt(certificate.scale));
  for (const term of certificate.terms) {
    const row = lookup.get(JSON.stringify([term.base, term.rows, term.columns]));
    if (!row) throw Error('unknown Gram minor');
    const coefficient = BigInt(term.coefficient);
    row.forEach((x, i) => target[i] -= coefficient * BigInt(x));
  }
  return BigInt(certificate.scale) !== 0n && target.every(x => x === 0n);
}

function findCertificate(word, sites, colors) {
  const data = gramRows(word, sites, colors);
  if (!data.rows.length) return null;
  const modular = modularBasis(data.rows);
  const factors = Array.from({length: colors}, (_, i) => [i, 0]);
  for (let i = 0; i < colors; i++) {
    for (let j = i + 1; j < colors; j++) factors.push([i, j + 1]);
  }
  for (let a = 0; a < factors.length; a++) {
    for (let b = a; b < factors.length; b++) {
      for (let c = b; c < factors.length; c++) {
        const certificate = exactCertificate(data, modular, [factors[a], factors[b], factors[c]]);
        if (certificate) return certificate;
      }
    }
  }
  return null;
}


function leanPolynomial(polynomial) {
  return '[' + [...polynomial].sort((a, b) => a[0] - b[0])
    .map(([key, coefficient]) => '(' + key + ', ' + coefficient + ')').join(', ') + ']';
}

function sparseRow(data, coefficients) {
  const result = new Map();
  data.monomials.forEach((term, i) => {
    if (coefficients[i]) result.set(term.reduce((key, color) => key * primeKeys[color], 1),
      BigInt(coefficients[i]));
  });
  return result;
}

function addWeightedPolynomial(total, polynomial, coefficient) {
  const result = new Map(total);
  for (const [key, value] of polynomial) {
    const next = (result.get(key) || 0n) + coefficient * value;
    if (next) result.set(key, next);
    else result.delete(key);
  }
  return result;
}

function emitLean(records, namespace = 'Erdos132.ObserverGramCertificates') {
  if (!/^[A-Za-z0-9_.]+$/.test(namespace)) throw Error('invalid Lean namespace');
  const lines = [
    'import ReflectedGramSoundness',
    'import PatternRestriction',
    '',
    'namespace ' + namespace,
    '',
    'open Erdos132.ReflectedSparse Erdos132.ReflectedPattern',
    'open Erdos132.PatternRestriction',
    '',
    'set_option maxHeartbeats 0',
    'set_option maxRecDepth 150000',
    ''
  ];
  const exports = [];
  for (const record of records) {
    const certificate = record.certificate;
    if (!verifyCertificate(certificate)) throw Error('invalid certificate');
    const name = record.name || ('Core' + record.coreId + 'Spokes' + record.observerSpokes.join(''));
    if (!/^[A-Za-z0-9]+$/.test(name)) throw Error('invalid Lean namespace');
    const data = gramRows(certificate.word, certificate.sites, certificate.colors);
    const byMinor = new Map(data.rows.map(row =>
      [JSON.stringify([row.base, row.rows, row.columns]), sparseRow(data, row.coefficients)]));
    const packedWord = data.word.reduce((word, color, i) => word + (BigInt(color) << BigInt(3 * i)), 0n);
    const wordLiteral = '0x' + packedWord.toString(16);
    const terms = certificate.terms.map(term => ({
      packed: [term.base, ...term.rows, ...term.columns]
        .reduce((word, vertex, i) => word + (BigInt(vertex) << BigInt(4 * i)), 0n),
      coefficient: BigInt(term.coefficient),
      polynomial: byMinor.get(JSON.stringify([term.base, term.rows, term.columns]))
    }));
    lines.push('namespace ' + name, '',
      'private abbrev tbl := table ' + data.sites + ' ' + data.colors + ' ' + wordLiteral, '');
    terms.forEach((term, i) => lines.push(
      'private theorem minor_' + i + ' : minor tbl 0x' + term.packed.toString(16) +
      ' = ' + leanPolynomial(term.polynomial) + ' := by decide +kernel'));
    lines.push('', 'private def tail_' + terms.length + ' : List WeightedMinor := []',
      'private theorem value_' + terms.length + ' : sumTerms tbl tail_' + terms.length + ' = [] := rfl');
    let total = new Map();
    for (let i = terms.length - 1; i >= 0; i--) {
      const term = terms[i];
      const weight = '[(1, ' + term.coefficient + ')]';
      total = addWeightedPolynomial(total, term.polynomial, term.coefficient);
      lines.push(
        'private def tail_' + i + ' : List WeightedMinor := (0x' +
          term.packed.toString(16) + ', ' + weight + ') :: tail_' + (i + 1),
        'private theorem value_' + i + ' : sumTerms tbl tail_' + i + ' = ' + leanPolynomial(total) + ' := by',
        '  change add (mul ' + weight + ' (minor tbl 0x' + term.packed.toString(16) +
          ')) (sumTerms tbl tail_' + (i + 1) + ') = _',
        '  rw [minor_' + i + ', value_' + (i + 1) + '] <;> decide +kernel');
    }
    const factors = '[' + certificate.factors.map(([a, b]) => '(' + a + ', ' + b + ')').join(', ') + ']';
    lines.push('', 'def certificate : Certificate :=',
      '  { word := ' + wordLiteral + ', scale := ' + certificate.scale + ',',
      '    factors := ' + factors + ', terms := tail_0 }',
      '',
      'theorem all_checked : checked ' + data.sites + ' ' + data.colors + ' certificate = true := by',
      '  change (factorsValid ' + data.colors +
        ' certificate && isZero (sub (mul (constant ' + certificate.scale +
        ') (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true',
      '  rw [value_0] <;> decide +kernel',
      '',
      'def pattern : Colouring ' + data.sites + ' ' + data.colors + ' := colour certificate.word',
      '',
      'theorem no_realization : ¬ Realizable pattern := by',
      '  rintro ⟨p, x, hp, hx, edges⟩',
      '  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)',
      '',
      'end ' + name,
      '',
      '#print axioms ' + name + '.all_checked',
      '#print axioms ' + name + '.no_realization',
      '');
    exports.push(namespace + '.' + name + '.all_checked',
      namespace + '.' + name + '.no_realization');
  }
  lines.push('end ' + namespace, '');
  return {source: lines.join('\n'), exports};
}


function degreeKeys(colors, degree) {
  const result = [];
  function visit(remaining, first, key) {
    if (!remaining) {
      result.push(key);
      return;
    }
    for (let color = first; color < colors; color++) {
      const next = key * primeKeys[color];
      if (!Number.isSafeInteger(next)) throw Error('monomial key exceeds exact integer range');
      visit(remaining - 1, color, next);
    }
  }
  visit(degree, 0, 1);
  return result;
}

function multiplySparse(left, right) {
  const result = new Map();
  for (const [a, x] of left) {
    for (const [b, y] of right) {
      const key = a * b;
      if (!Number.isSafeInteger(key)) throw Error('monomial key exceeds exact integer range');
      const value = (result.get(key) || 0n) + x * y;
      if (value) result.set(key, value);
      else result.delete(key);
    }
  }
  return result;
}

function sparseFactor(factor) {
  const polynomial = new Map([[primeKeys[factor[0]], 1n]]);
  if (factor[1]) {
    const key = primeKeys[factor[1] - 1];
    const value = (polynomial.get(key) || 0n) - 1n;
    if (value) polynomial.set(key, value);
    else polynomial.delete(key);
  }
  return polynomial;
}

function liftedGramSpan(word, sites, colors, degree) {
  if (degree < 3) throw Error('Gram multiples require degree at least three');
  const data = gramRows(word, sites, colors);
  const keys = degreeKeys(colors, degree);
  const positions = new Map(keys.map((key, i) => [key, i]));
  const weights = degreeKeys(colors, degree - 3);
  const rows = [];
  data.rows.forEach((minor, minorIndex) => {
    const polynomial = sparseRow(data, minor.coefficients);
    for (const weight of weights) {
      const coefficients = Array(keys.length).fill(0);
      for (const [key, coefficient] of polynomial) coefficients[positions.get(key * weight)] = Number(coefficient);
      rows.push({coefficients, minorIndex, weight});
    }
  });
  return {data, degree, keys, positions, rows, modular: modularBasis(rows)};
}

function proveTarget(span, target, factors) {
  let product = new Map(target.map(([key, coefficient]) => [key, BigInt(coefficient)]));
  for (const factor of factors) product = multiplySparse(product, sparseFactor(factor));
  const right = Array(span.keys.length).fill(0);
  for (const [key, coefficient] of product) {
    if (!span.positions.has(key)) throw Error('target has wrong homogeneous degree');
    if (!Number.isSafeInteger(Number(coefficient))) throw Error('target coefficient exceeds safe modular input range');
    right[span.positions.get(key)] = Number(coefficient);
  }
  if (!span.modular.contains(right)) return null;
  const selected = span.modular.selected.map(i => span.rows[i]);
  const matrix = span.modular.pivots.map(column => selected.map(row => row.coefficients[column]));
  const witness = solveIntegerSystem(matrix, span.modular.pivots.map(column => right[column]));
  const residual = right.map(x => BigInt(x) * witness.scale);
  const combination = new Map();
  selected.forEach((row, i) => {
    const coefficient = witness.coefficients[i];
    if (!coefficient) return;
    row.coefficients.forEach((value, column) => residual[column] -= coefficient * BigInt(value));
    if (!combination.has(row.minorIndex)) combination.set(row.minorIndex, new Map());
    const polynomial = combination.get(row.minorIndex);
    polynomial.set(row.weight, (polynomial.get(row.weight) || 0n) + coefficient);
  });
  if (residual.some(value => value !== 0n)) return null;
  const terms = [...combination].map(([index, polynomial]) => {
    const minor = span.data.rows[index];
    return {base: minor.base, rows: minor.rows, columns: minor.columns,
      weight: [...polynomial].filter(([, value]) => value !== 0n).map(([key, value]) => [key, String(value)])};
  });
  return {sites: span.data.sites, colors: span.data.colors, word: span.data.word.join(''),
    target: target.map(([key, coefficient]) => [key, String(coefficient)]),
    scale: String(witness.scale), nonzeroFactors: factors, terms,
    discovery: {prime: span.modular.prime, rank: selected.length, degree: span.degree}};
}


function verifyTarget(certificate) {
  const {colors, nonzeroFactors} = certificate;
  if (!BigInt(certificate.scale)) return false;
  if (nonzeroFactors.some(([a, b]) => !Number.isInteger(a) || !Number.isInteger(b) ||
      a < 0 || a >= colors || b < 0 || b > colors || b === a + 1)) return false;
  const data = gramRows(certificate.word, certificate.sites, colors);
  const lookup = new Map(data.rows.map(row =>
    [JSON.stringify([row.base, row.rows, row.columns]), sparseRow(data, row.coefficients)]));
  let left = new Map(certificate.target.map(([key, value]) =>
    [key, BigInt(value) * BigInt(certificate.scale)]));
  for (const factor of nonzeroFactors) left = multiplySparse(left, sparseFactor(factor));
  for (const term of certificate.terms) {
    const minor = lookup.get(JSON.stringify([term.base, term.rows, term.columns]));
    if (!minor) return false;
    const weight = new Map(term.weight.map(([key, value]) => [key, BigInt(value)]));
    left = addWeightedPolynomial(left, multiplySparse(weight, minor), -1n);
  }
  return left.size === 0;
}

module.exports = {primeKeys, gramRows, cubicProduct, findCertificate, verifyCertificate,
  emitLean, liftedGramSpan, proveTarget, verifyTarget, multiplySparse, sparseFactor,
  leanPolynomial, sparseRow, addWeightedPolynomial};



