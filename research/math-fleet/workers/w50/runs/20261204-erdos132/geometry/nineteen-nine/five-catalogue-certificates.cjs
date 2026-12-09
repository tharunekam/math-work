'use strict';

function parseExact(line) {
  return JSON.parse(line.replace(/("(?:\\.|[^"\\])*")|(-?\d+)/g,
    (whole, string, integer) => string || JSON.stringify(integer)));
}

function checkOriginal(certificate) {
  const sites = Number(certificate.n);
  const labels = certificate.pattern.map(Number);
  if (!Number.isInteger(sites) || sites < 4 || sites > 16 ||
      labels.length !== sites * (sites - 1) / 2) throw new Error('Invalid site count');
  const colors = Math.max(...labels) + 1;
  if (colors < 1 || colors > 8 || labels.some(color => !Number.isInteger(color) || color < 0) ||
      new Set(labels).size !== colors) throw new Error('Invalid color labels');
  const table = Array.from({length: sites}, () => Array(sites).fill(-1));
  let edge = 0;
  for (let i = 0; i < sites; i++) {
    for (let j = i + 1; j < sites; j++) table[i][j] = table[j][i] = labels[edge++];
  }
  const zero = Array(colors).fill(0).join(',');
  const add = (left, right, scale = 1n) => {
    const result = new Map(left);
    for (const [key, value] of right) {
      const sum = (result.get(key) || 0n) + scale * value;
      if (sum) result.set(key, sum);
      else result.delete(key);
    }
    return result;
  };
  const multiply = (left, right) => {
    let result = new Map();
    for (const [leftKey, leftValue] of left) {
      const leftExponents = leftKey.split(',').map(Number);
      for (const [rightKey, rightValue] of right) {
        const exponents = rightKey.split(',').map((value, index) => Number(value) + leftExponents[index]);
        result = add(result, new Map([[exponents.join(','), leftValue * rightValue]]));
      }
    }
    return result;
  };
  const variable = color => {
    if (!Number.isInteger(color) || color < 0 || color >= colors) throw new Error('Invalid variable');
    return new Map([[Array.from({length: colors}, (_, index) => Number(index === color)).join(','), 1n]]);
  };
  const entry = (base, i, j) => {
    if (i === j) return add(variable(table[base][i]), variable(table[base][i]));
    return add(add(variable(table[base][i]), variable(table[base][j])), variable(table[i][j]), -1n);
  };
  const permutations = [[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[2,1,0,-1],[1,0,2,-1]];
  const minor = (base, rows, columns) => {
    if (!Number.isInteger(base) || base < 0 || base >= sites) throw new Error('Invalid base');
    for (const triple of [rows, columns]) {
      if (triple.length !== 3 || new Set(triple).size !== 3 ||
          triple.some(vertex => !Number.isInteger(vertex) || vertex < 0 || vertex >= sites || vertex === base)) {
        throw new Error('Invalid Gram minor');
      }
    }
    let result = new Map();
    for (const [a,b,c,sign] of permutations) {
      const product = multiply(multiply(entry(base,rows[0],columns[a]),
        entry(base,rows[1],columns[b])),entry(base,rows[2],columns[c]));
      result = add(result,product,BigInt(sign));
    }
    return result;
  };
  const scale = BigInt(certificate.scale);
  if (!scale) throw new Error('Zero certificate scale');
  let difference = new Map([[zero,scale]]);
  for (const [indices, rawExponent] of certificate.product) {
    const factor = indices.map(Number), exponent = Number(rawExponent);
    if (![1,2].includes(factor.length) || !Number.isInteger(exponent) || exponent < 1) {
      throw new Error('Invalid product factor');
    }
    if (factor.length === 2 && factor[0] === factor[1]) throw new Error('Zero product factor');
    const polynomial = factor.length === 1 ? variable(factor[0]) :
      add(variable(factor[0]), variable(factor[1]), -1n);
    for (let i = 0; i < exponent; i++) difference = multiply(difference, polynomial);
  }
  for (const [rawBase, rawRows, rawColumns, multiplier] of certificate.terms) {
    let weight = new Map();
    for (const [rawCoefficient, rawExponents] of multiplier) {
      const exponents = rawExponents.map(Number);
      if (exponents.length !== colors || exponents.some(value => !Number.isInteger(value) || value < 0)) {
        throw new Error('Invalid multiplier exponents');
      }
      weight = add(weight,new Map([[exponents.join(','),BigInt(rawCoefficient)]]));
    }
    difference = add(difference, multiply(weight, minor(Number(rawBase),
      rawRows.map(Number),rawColumns.map(Number))),-1n);
  }
  return difference.size === 0;
}

function importCertificates(source) {
  const gram = require('./gram-span-certificates.cjs');
  const lines = source.trim().split('\n');
  const records = [];
  const degrees = {};
  for (let index = 0; index < lines.length; index++) {
    const input = parseExact(lines[index]);
    if (!checkOriginal(input)) throw new Error('Original identity failed at ' + index);
    const altered = JSON.parse(JSON.stringify(input));
    altered.scale = String(BigInt(altered.scale) + 1n);
    if (checkOriginal(altered)) throw new Error('Original scale mutation survived at ' + index);
    const sites = Number(input.n), word = input.pattern.map(Number).join('');
    const colors = Math.max(...input.pattern.map(Number)) + 1;
    const factors = input.product.flatMap(([indices, exponent]) =>
      Array.from({length: Number(exponent)}, () =>
        [Number(indices[0]), indices.length === 1 ? 0 : Number(indices[1]) + 1]));
    const span = gram.liftedGramSpan(word, sites, colors, factors.length);
    const certificate = gram.proveTarget(span, [[1,'1']], factors);
    if (!certificate || !gram.verifyTarget(certificate)) throw new Error('Base-zero reconstruction failed at ' + index);
    certificate.name = 'Pattern' + String(index).padStart(3,'0');
    const bad = JSON.parse(JSON.stringify(certificate));
    bad.scale = String(BigInt(bad.scale) + 1n);
    if (gram.verifyTarget(bad)) throw new Error('Reconstructed scale mutation survived at ' + index);
    records.push(certificate);
    degrees[factors.length] = (degrees[factors.length] || 0) + 1;
  }
  return {records, audit:{originalIdentities:lines.length,reconstructedIdentities:records.length,
    originalScaleMutationsRejected:lines.length,reconstructedScaleMutationsRejected:records.length,degrees}};
}

function emitGramPages(records, pageSize = 16) {
  const spectrum = require('./spectrum-target-lean.cjs');
  const namespace = 'Erdos132.FiveCatalogueGram';
  const files = [], pages = [];
  for (let start = 0; start < records.length; start += pageSize) {
    const selected = records.slice(start, start + pageSize);
    const module = 'FiveCatalogueGramPage' + String(start / pageSize).padStart(2,'0');
    const output = spectrum.emit(selected, namespace);
    files.push({name:'five-catalogue-gram/'+module+'.lean',body:output.source});
    pages.push({module,start,count:selected.length,exports:output.exports});
  }
  const pack = word => '0x'+Array.from(word,Number).reduce(
    (value,color,index)=>value+(BigInt(color)<<BigInt(3*index)),0n).toString(16);
  const source = `import PatternRestriction
${pages.map(page=>'import '+page.module).join('\n')}

namespace ${namespace}

open Erdos132.PatternRestriction Erdos132.ReflectedPattern

${records.map(record=>`theorem ${record.name}.no_realization :
    ¬ Realizable (colour (n := ${record.sites}) (k := ${record.colors}) ${pack(record.word)}) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := ${record.name}.forced p injective x distinct measured
  norm_num at impossible

#print axioms ${record.name}.no_realization
`).join('\n')}
end ${namespace}
`;
  files.push({name:'FiveCatalogueGramExclusions.lean',body:source});
  return {files,pages,exports:records.length*4};
}

module.exports = { parseExact, checkOriginal, importCertificates, emitGramPages };
