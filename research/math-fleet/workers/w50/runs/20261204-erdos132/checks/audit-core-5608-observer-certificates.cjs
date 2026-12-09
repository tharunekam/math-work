'use strict';

const PRIMES = [2, 3, 5, 7, 11, 13, 17];
const ZERO = '0000000';

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function addTerm(poly, powers, coefficient) {
  const next = (poly.get(powers) || 0n) + coefficient;
  if (next === 0n) poly.delete(powers);
  else poly.set(powers, next);
}

function add(left, right) {
  const result = new Map(left);
  for (const [powers, coefficient] of right) addTerm(result, powers, coefficient);
  return result;
}

function scale(poly, coefficient) {
  const result = new Map();
  for (const [powers, value] of poly) addTerm(result, powers, value * coefficient);
  return result;
}

function multiply(left, right) {
  const result = new Map();
  for (const [a, x] of left) {
    for (const [b, y] of right) {
      const powers = Array.from(a, (digit, index) => Number(digit) + Number(b[index])).join('');
      addTerm(result, powers, x * y);
    }
  }
  return result;
}

function variable(index) {
  assert(index >= 0 && index < 7, 'Variable index outside the palette');
  const powers = Array.from({ length: 7 }, (_, i) => i === index ? 1 : 0).join('');
  return new Map([[powers, 1n]]);
}

function constant(value) {
  return value === 0n ? new Map() : new Map([[ZERO, value]]);
}

function same(left, right) {
  if (left.size !== right.size) return false;
  for (const [powers, coefficient] of left) {
    if (right.get(powers) !== coefficient) return false;
  }
  return true;
}

function decodePrimeMonomial(encoded) {
  let remaining = BigInt(encoded);
  const powers = [];
  for (const prime of PRIMES) {
    let exponent = 0;
    while (remaining % BigInt(prime) === 0n && remaining > 1n) {
      remaining /= BigInt(prime);
      exponent += 1;
    }
    assert(exponent < 10, 'Exponent exceeds the independent decimal-vector codec');
    powers.push(exponent);
  }
  assert(remaining === 1n, 'A monomial uses an unregistered prime');
  return powers.join('');
}

function fromPairs(pairs) {
  const result = new Map();
  for (const [encoded, coefficient] of pairs) {
    addTerm(result, decodePrimeMonomial(encoded), BigInt(coefficient));
  }
  return result;
}

function leanPairs(text) {
  const tuples = Array.from(text.matchAll(/\((\d+),\s*(-?\d+)\)/g),
    match => [match[1], match[2]]);
  assert(text.replace(/\((\d+),\s*(-?\d+)\)/g, '').replace(/[\s,\[\]]/g, '') === '',
    'Unsupported polynomial literal');
  return fromPairs(tuples);
}

function tableFromWord(word, sites = 7) {
  assert(word.length === sites * (sites - 1) / 2, 'Wrong edge-word length');
  const table = Array.from({ length: sites }, () => new Array(sites).fill(null));
  let index = 0;
  for (let i = 0; i < sites; i += 1) {
    for (let j = i + 1; j < sites; j += 1) {
      const label = Number(word[index++]);
      assert(Number.isInteger(label) && label >= 0 && label < 7, 'Invalid edge label');
      table[i][j] = label;
      table[j][i] = label;
    }
  }
  return table;
}

function squaredDistance(table, i, j) {
  return i === j ? new Map() : variable(table[i][j]);
}

function gramMinor(table, base, rows, columns) {
  const matrix = rows.map(row => columns.map(column =>
    add(add(squaredDistance(table, base, row), squaredDistance(table, base, column)),
      scale(squaredDistance(table, row, column), -1n))));
  const permutations = [
    [[0, 1, 2], 1n], [[0, 2, 1], -1n], [[1, 0, 2], -1n],
    [[1, 2, 0], 1n], [[2, 0, 1], 1n], [[2, 1, 0], -1n]
  ];
  let result = new Map();
  for (const [permutation, sign] of permutations) {
    let term = constant(sign);
    for (let row = 0; row < 3; row += 1) {
      term = multiply(term, matrix[row][permutation[row]]);
    }
    result = add(result, term);
  }
  return result;
}

function factor(pair) {
  const [first, second] = pair;
  assert(first >= 0 && first < 7 && second >= 0 && second <= 7,
    'Factor outside the palette');
  assert(second === 0 || first !== second - 1, 'A factor is identically zero');
  return second === 0 ? variable(first) :
    add(variable(first), scale(variable(second - 1), -1n));
}

function factorProduct(factors) {
  return factors.reduce((result, pair) => multiply(result, factor(pair)), constant(1n));
}

function packWord(word) {
  return Array.from(word, Number).reduce(
    (packed, color, index) => packed + (BigInt(color) << BigInt(3 * index)), 0n);
}

function decodeWord(packed, sites = 7) {
  return Array.from({ length: sites * (sites - 1) / 2 },
    (_, index) => Number((BigInt(packed) >> BigInt(3 * index)) & 7n)).join('');
}

function packMinor(term) {
  return [term.base, ...term.rows, ...term.columns].reduce(
    (packed, site, index) => packed + (BigInt(site) << BigInt(4 * index)), 0n);
}

function parsedVector(source, name) {
  const definition = source.indexOf('def ' + name + ' :');
  assert(definition >= 0, 'Missing vector ' + name);
  const start = source.indexOf('![', definition);
  assert(start >= 0, 'Missing vector literal ' + name);
  let depth = 0;
  let end = start + 1;
  for (; end < source.length; end += 1) {
    if (source[end] === '[') depth += 1;
    if (source[end] === ']') depth -= 1;
    if (depth === 0) break;
  }
  const literal = source.slice(start, end + 1).replace(/!\[/g, '[')
    .replace(/0x[0-9a-f]+/g, text => '"' + text + '"');
  assert(/^[\s\[\],\dxa-f"]+$/.test(literal), 'Unsupported vector syntax ' + name);
  return JSON.parse(literal);
}

function joinedWord(coreWord, spokes) {
  const core = tableFromWord(coreWord, 6);
  let word = '';
  for (let i = 0; i < 7; i += 1) {
    for (let j = i + 1; j < 7; j += 1) word += j === 6 ? spokes[i] : core[i][j];
  }
  return word;
}

function namespaceBody(source, name) {
  const start = source.indexOf('\nnamespace ' + name + '\n');
  assert(start >= 0, 'Missing certificate namespace ' + name);
  const end = source.indexOf('\nend ' + name + '\n', start);
  assert(end > start, 'Missing namespace end ' + name);
  return source.slice(start, end);
}

function auditRows(census, source) {
  const names = ['targetWord', 'entryWord', 'choice', 'siteMap', 'colorMap', 'profiles'];
  const data = Object.fromEntries(names.map(name => [name, parsedVector(source, name)]));
  assert(data.targetWord.length === 35 && data.entryWord.length === 120, 'Row dimensions changed');
  assert(data.choice.length === 120 && data.siteMap.length === 120 &&
    data.colorMap.length === 120 && data.profiles.length === 120, 'Incomplete row vectors');
  const targetTables = data.targetWord.map((packed, index) => {
    const word = decodeWord(packed);
    assert(word === joinedWord(census.core.word, census.targets[index]), 'Target word differs');
    return tableFromWord(word);
  });
  let directedEdges = 0;
  let rowMutationsRejected = 0;
  for (let entry = 0; entry < 120; entry += 1) {
    const word = decodeWord(data.entryWord[entry]);
    const profile = data.profiles[entry].join('');
    assert(profile === census.profiles[entry], 'Profile order differs');
    assert(word === joinedWord(census.core.word, profile), 'Entry word differs from its profile');
    const table = tableFromWord(word);
    const sites = data.siteMap[entry];
    const colors = data.colorMap[entry];
    assert(sites.length === 7 && new Set(sites).size === 7 &&
      sites.every(site => site >= 0 && site < 7), 'Site map is not a permutation');
    assert(colors.length === 7 && new Set(colors).size === 7 &&
      colors.every(color => color >= 0 && color < 7), 'Color map is not a permutation');
    const choice = data.choice[entry];
    assert(choice >= 0 && choice < 35, 'Target choice is outside the vector');
    function edgesAgree(target) {
      for (let i = 0; i < 7; i += 1) {
        for (let j = 0; j < 7; j += 1) {
          if (i !== j && table[sites[i]][sites[j]] !== colors[target[i][j]]) return false;
        }
      }
      return true;
    }
    assert(edgesAgree(targetTables[choice]), 'A directed relabeling identity fails');
    directedEdges += 42;
    if (!edgesAgree(targetTables[(choice + 1) % 35])) rowMutationsRejected += 1;
  }
  assert(rowMutationsRejected === 120, 'A corrupted target choice was accepted');
  return { entries: 120, targets: 35, directedEdges, rowMutationsRejected };
}

function auditCertificates(census, certificates, pages) {
  const records = certificates.cubicCertificates.map(record => ({
    ...record.certificate, kind: 'cubic', name: 'Core5608Spokes' + record.observerSpokes.join('')
  })).concat(certificates.higherDegreeCertificates.map(record => ({ ...record, kind: 'quartic' })));
  assert(records.length === 35, 'Wrong certificate count');
  const certified = new Set();
  let minorIdentities = 0;
  let suffixIdentities = 0;
  let scaleMutationsRejected = 0;
  let coefficientMutationsRejected = 0;
  let sourceMinorMutationsRejected = 0;
  const details = [];
  for (const record of records) {
    const profile = record.name.replace(/^Core5608Spokes|^Spokes/, '');
    assert(record.word === joinedWord(census.core.word, profile), 'Certificate word differs');
    assert(!certified.has(profile), 'Duplicate certificate');
    certified.add(profile);
    const table = tableFromWord(record.word);
    assert(new Set(record.word).size === 7, 'An unused color needs separate nonzero handling');
    const scaleValue = BigInt(record.scale);
    assert(scaleValue !== 0n, 'Zero certificate scale');
    const factors = record.kind === 'cubic' ? record.factors : record.nonzeroFactors;
    const target = record.kind === 'cubic' ? constant(1n) : fromPairs(record.target);
    const unscaled = multiply(target, factorProduct(factors));
    const expected = scale(unscaled, scaleValue);
    const minors = record.terms.map(term => gramMinor(table, term.base, term.rows, term.columns));
    const weights = record.terms.map(term => record.kind === 'cubic' ?
      constant(BigInt(term.coefficient)) : fromPairs(term.weight));
    const suffixes = new Array(record.terms.length + 1);
    suffixes[record.terms.length] = new Map();
    for (let index = record.terms.length - 1; index >= 0; index -= 1) {
      suffixes[index] = add(multiply(weights[index], minors[index]), suffixes[index + 1]);
    }
    assert(same(suffixes[0], expected), 'Exact Gram identity fails at ' + profile);
    if (!same(suffixes[0], scale(unscaled, scaleValue + 1n))) scaleMutationsRejected += 1;
    const mutantWeight = add(weights[0], constant(1n));
    const mutantSum = add(multiply(mutantWeight, minors[0]), suffixes[1]);
    if (!same(mutantSum, expected)) coefficientMutationsRejected += 1;

    const page = pages.find(item => item.body.includes('\nnamespace ' + record.name + '\n'));
    assert(page, 'Missing emitted source for ' + profile);
    const body = namespaceBody(page.body, record.name);
    const packed = body.match(/private abbrev tbl := table 7 7 (0x[0-9a-f]+)/);
    assert(packed && BigInt(packed[1]) === packWord(record.word), 'Emitted word differs');
    const scaleMatch = body.match(/scale := (-?\d+)/);
    assert(scaleMatch && BigInt(scaleMatch[1]) === scaleValue, 'Emitted scale differs');
    const factorMatch = body.match(/(?:nonzeroFactors|factors) := (\[[^\n]*\])/);
    assert(factorMatch, 'Missing emitted factor list');
    const emittedFactors = Array.from(factorMatch[1].matchAll(/\((\d+),\s*(\d+)\)/g),
      match => [Number(match[1]), Number(match[2])]);
    assert(JSON.stringify(emittedFactors) === JSON.stringify(factors), 'Emitted factors differ');
    const wordMatches = Array.from(body.matchAll(/word := (0x[0-9a-f]+)/g));
    assert(wordMatches.length === 1 && BigInt(wordMatches[0][1]) === packWord(record.word),
      'Emitted certificate or system word differs');
    if (record.kind === 'quartic') {
      const codes = body.match(/private def codes : List Nat := \[([^\n]*)\]/);
      assert(codes, 'Missing minor bank codes');
      const actualCodes = codes[1].split(',').map(code => BigInt(code.trim()));
      assert(actualCodes.length === record.terms.length &&
        actualCodes.every((code, index) => code === packMinor(record.terms[index])),
        'Emitted minor bank differs');
      assert(body.includes('def target : Poly := (mul (constant (1)) (constant 1))') &&
        same(target, constant(1n)), 'Emitted constant target differs');
    }

    const minorLines = Array.from(body.matchAll(
      /private theorem minor_(\d+) : [^\n]*? = (\[[^\n]*\]) := by decide \+kernel/g));
    assert(minorLines.length === minors.length &&
      new Set(minorLines.map(match => match[1])).size === minors.length,
      'Incomplete emitted minor table');
    for (const match of minorLines) {
      const index = Number(match[1]);
      const literal = leanPairs(match[2]);
      if (record.kind === 'cubic') {
        const actualCode = match[0].match(/minor tbl (0x[0-9a-f]+)/);
        assert(actualCode && BigInt(actualCode[1]) === packMinor(record.terms[index]),
          'Emitted minor code differs');
      } else {
        const bankIndex = match[0].match(/bank.getD (\d+) \[\]/);
        assert(bankIndex && Number(bankIndex[1]) === index, 'Emitted bank index differs');
      }
      assert(index < minors.length && same(literal, minors[index]), 'Emitted minor differs');
      if (index === 0 && !same(add(literal, constant(1n)), minors[index])) {
        sourceMinorMutationsRejected += 1;
      }
      minorIdentities += 1;
    }

    const tails = Array.from(body.matchAll(
      /private def tail_(\d+) : [^\n]*? := \((0x[0-9a-f]+|\d+), (\[[^\n]*\])\) :: tail_(\d+)/g));
    assert(tails.length === record.terms.length &&
      new Set(tails.map(match => match[1])).size === record.terms.length,
      'Incomplete emitted weighted combination');
    for (const match of tails) {
      const index = Number(match[1]);
      assert(Number(match[4]) === index + 1, 'Broken suffix chain');
      const code = BigInt(match[2]);
      assert(code === (record.kind === 'cubic' ? packMinor(record.terms[index]) : BigInt(index)),
        'Minor reference differs');
      assert(same(leanPairs(match[3]), weights[index]), 'Emitted weight differs');
    }

    const values = Array.from(body.matchAll(
      /private theorem value_(\d+) : (?:sumTerms tbl|weighted bank) tail_(\d+) = (\[[^\n]*\]) := by/g));
    assert(values.length === record.terms.length &&
      new Set(values.map(match => match[1])).size === record.terms.length,
      'Incomplete emitted suffix values');
    for (const match of values) {
      const index = Number(match[1]);
      assert(Number(match[2]) === index && index < record.terms.length &&
        same(leanPairs(match[3]), suffixes[index]), 'Emitted suffix polynomial differs');
      suffixIdentities += 1;
    }
    details.push({ profile, degree: record.kind === 'cubic' ? 3 : 4,
      terms: record.terms.length, page: page.name });
  }
  assert(census.targets.every(profile => certified.has(profile)), 'A canonical target is uncovered');
  assert(scaleMutationsRejected === 35 && coefficientMutationsRejected === 35 &&
    sourceMinorMutationsRejected === 35, 'A corrupted algebra certificate was accepted');
  return { identities: 35, cubic: 25, quartic: 10, minorIdentities, suffixIdentities,
    scaleMutationsRejected, coefficientMutationsRejected, sourceMinorMutationsRejected, details };
}

function audit(census, certificates, rowsSource, pages) {
  return { algebra: auditCertificates(census, certificates, pages),
    rows: auditRows(census, rowsSource) };
}

module.exports = { audit, auditRows, auditCertificates };
if (typeof require !== 'undefined' && require.main === module) {
  const fs = require('fs');
  const path = require('path');
  const directory = process.argv[2];
  if (!directory) throw new Error('Provide the geometry/nineteen-nine directory');
  const read = name => fs.readFileSync(path.join(directory, name), 'utf8');
  const census = JSON.parse(read('core-5608-observer-census.json'));
  const certificates = JSON.parse(read('core-5608-observer-certificates.json'));
  const pages = fs.readdirSync(path.join(directory, 'core-5608-gram'))
    .filter(name => /GramPage\d+\.lean$/.test(name))
    .map(name => ({ name, body: read(path.join('core-5608-gram', name)) }));
  process.stdout.write(JSON.stringify(audit(census, certificates,
    read('Core5608ObserverRows.lean'), pages), null, 2) + '\n');
}
