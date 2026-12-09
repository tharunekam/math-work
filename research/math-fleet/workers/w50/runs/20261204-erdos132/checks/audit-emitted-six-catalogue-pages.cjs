'use strict';

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function literal(source, name) {
  const declaration = source.indexOf('def ' + name + ' ');
  assert(declaration >= 0, 'Missing definition ' + name);
  const start = source.indexOf('[', source.indexOf(':=', declaration));
  let depth = 0;
  for (let cursor = start; cursor < source.length; cursor++) {
    if (source[cursor] === '[') depth++;
    if (source[cursor] === ']') depth--;
    if (depth === 0) return source.slice(start, cursor + 1).replaceAll('!', '');
  }
  throw new Error('Unclosed literal ' + name);
}

function vector(source, name) {
  return JSON.parse(literal(source, name));
}

function hexValues(source, name) {
  return literal(source, name).match(/0x[0-9a-f]+/g);
}

function permutations() {
  const output = [];
  function enumerate(order, used) {
    if (order.length < 6) {
      for (let site = 0; site < 6; site++) {
        if ((used & (1 << site)) === 0) enumerate([...order, site], used | (1 << site));
      }
      return;
    }
    let rest = order;
    const choices = [];
    while (rest.length > 1) {
      const first = rest[0];
      choices.push(first);
      rest = rest.slice(1).map(site => (site === 0 ? first : site) - 1);
    }
    const index = choices.reduce((value, choice, depth) =>
      value * (6 - depth) + choice, 0);
    let reconstructed = [0];
    for (let depth = choices.length - 1; depth >= 0; depth--) {
      const first = choices[depth];
      reconstructed = [first, ...reconstructed.map(site =>
        site + 1 === first ? 0 : site + 1)];
    }
    assert(reconstructed.join(',') === order.join(','), 'Permutation inverse');
    output.push({order, index});
  }
  enumerate([], 0);
  assert(output.length === 720, 'Permutation count');
  assert(new Set(output.map(row => row.index)).size === 720, 'Byte offset coverage');
  assert(output.every(row => row.index >= 0 && row.index < 720), 'Byte offset bounds');
  return output;
}

function matrix(word) {
  const values = Array.from(word, Number);
  assert(values.length === 15, 'Model edge count');
  const table = Array.from({length: 6}, () => Array(6).fill(0));
  let edge = 0;
  for (let i = 0; i < 6; i++) {
    for (let j = i + 1; j < 6; j++) {
      table[i][j] = table[j][i] = values[edge++];
    }
  }
  return table;
}

function auditCore(input, catalogue, files) {
  const byName = new Map(files.map(file => [file.name, file.body]));
  const stem = input.id === 4 ? 'CoreFour' : 'CoreTwentyNine';
  const directory = input.id === 4 ? 'core-four-support/' : 'core-twenty-nine-support/';
  const rows = vector(input.rowsSource, 'core');
  const positions = vector(input.supportSource, 'positions');
  const masks = hexValues(input.supportSource, 'mask').map(BigInt);
  const aggregate = byName.get(stem + 'CatalogueSupport.lean');
  assert(aggregate, 'Missing aggregate module');
  const dispatch = [...aggregate.matchAll(/\.Page(\d+)\.checked (\d+) omitted a b c d e/g)];
  assert(dispatch.length === 831, 'Aggregate proof dispatch count');
  for (let index = 0; index < dispatch.length; index++) {
    assert(16 * Number(dispatch[index][1]) + Number(dispatch[index][2]) === index,
      'Aggregate proof dispatch mismatch');
  }
  const routes = [...aggregate.matchAll(
    /\.Page(\d+)\.certificate ⟨index\.val - (\d+), by/g)];
  assert(routes.length === 52, 'Aggregate certificate branch count');
  for (let page = 0; page < routes.length; page++) {
    assert(Number(routes[page][1]) === page && Number(routes[page][2]) === 16 * page,
      'Aggregate certificate offset mismatch');
  }
  const thresholds = [...aggregate.slice(
    aggregate.indexOf('def certificate'), aggregate.indexOf('theorem checked')
  ).matchAll(/index\.val < (\d+)/g)].map(match => Number(match[1]));
  assert(thresholds.length === 51 &&
    thresholds.every((value, page) => value === 16 * (page + 1)),
    'Aggregate branch threshold mismatch');

  const pairIndices = [];
  for (let i = 0; i < 5; i++) {
    for (let j = i + 1; j < 5; j++) pairIndices.push([i, j]);
  }
  const orders = permutations();
  const frames = positions.map((pins, omitted) => {
    assert(pins.join(',') === [0, 1, 2, 3, 4, 5].filter(i => i !== omitted).join(','),
      'Frame position order');
    return pairIndices.map(([i, j]) => rows[pins[i]][pins[j]]);
  });
  const flags = masks.map(mask => Array.from({length: 16807}, (_, code) =>
    ((mask >> BigInt(code)) & 1n) === 1n));
  const result = {
    coreId: input.id, pages: 0, models: 0, checkedBytes: 0,
    rejectedBytes: 0, completionBytes: 0, distinctCompletions: 0,
    fullPaletteRows: 0, fullPaletteAdmitted: 0, aggregateProofBranches: dispatch.length,
    aggregateCertificateBranches: routes.length, fullPaletteWitness: null
  };
  for (let omitted = 0; omitted < 6; omitted++) {
    const initial = frames[omitted].reduce((bits, color) => bits | (1 << color), 0);
    for (let code = 0; code < 16807; code++) {
      let bits = initial;
      let remainder = code;
      for (let spoke = 0; spoke < 5; spoke++) {
        bits |= 1 << (remainder % 7);
        remainder = Math.floor(remainder / 7);
      }
      result.fullPaletteRows++;
      if (bits !== 127) continue;
      assert(flags[omitted][code], 'Full palette row absent from source mask');
      result.fullPaletteAdmitted++;
      if (result.fullPaletteWitness === null) result.fullPaletteWitness = {omitted, code};
    }
  }
  for (let page = 0; page < 52; page++) {
    const moduleName = stem + 'SupportPage' + String(page).padStart(2, '0');
    const name = directory + moduleName + '.lean';
    const source = byName.get(name);
    assert(source, 'Missing emitted page ' + name);
    const size = Number(source.match(/private def localWords : Fin (\d+)/)[1]);
    const start = Number(source.match(/⟨(\d+) \+ index\.val/)[1]);
    assert(start === 16 * page && size === Math.min(16, 831 - start), 'Page range');
    const packedWords = hexValues(source, 'localWords').map(BigInt);
    const packedData = hexValues(source, 'data');
    assert(packedWords.length === size && packedData.length === size * 6, 'Page literals');
    assert(source.includes(
      '(data index omitted >>> (8 * (120 * a.val + 24 * b.val + 6 * c.val + 2 * d.val + e.val))) % 256'
    ), 'Certificate byte extraction changed');
    assert(source.includes('Check (frame omitted) (Erdos132.' + stem + 'Support.mask omitted)'),
      'Page support target changed');
    assert(source.includes('#print axioms Erdos132.' + stem + 'CatalogueSupport.Page' +
      String(page).padStart(2, '0') + '.checked'), 'Page export missing');
    for (let local = 0; local < size; local++) {
      const entry = catalogue.models[start + local];
      const decoded = Array.from({length: 15}, (_, edge) =>
        Number((packedWords[local] >> (3n * BigInt(edge))) & 7n)).join('');
      assert(decoded === entry.word && packedWords[local] >> 45n === 0n,
        'Packed catalogue word changed');
      const model = matrix(decoded);
      for (let omitted = 0; omitted < 6; omitted++) {
        const packed = packedData[local * 6 + omitted].slice(2).padStart(1440, '0');
        assert(packed.length === 1440, 'Certificate byte width');
        const bytes = Array.from({length: 720}, (_, index) =>
          Number.parseInt(packed.slice(1438 - 2 * index, 1440 - 2 * index), 16));
        const target = frames[omitted];
        for (const {order, index} of orders) {
          const old = pairIndices.map(([i, j]) => model[order[i]][order[j]]);
          const code = bytes[index];
          result.checkedBytes++;
          if (code < 100) {
            const first = Math.floor(code / 10);
            const second = code % 10;
            assert((old[first] === old[second]) !== (target[first] === target[second]),
              'Invalid emitted rejection byte');
            result.rejectedBytes++;
            continue;
          }
          assert(code === 100, 'Unexpected completion byte');
          const colors = Array(6).fill(-1);
          let occupied = 0;
          for (let edge = 0; edge < 10; edge++) {
            const from = old[edge];
            const to = target[edge];
            if (colors[from] >= 0) {
              assert(colors[from] === to, 'Conflicting bound source color');
            } else {
              assert((occupied & (1 << to)) === 0, 'Conflicting target color');
              colors[from] = to;
              occupied |= 1 << to;
            }
          }
          const free = [0, 1, 2, 3, 4, 5].filter(color => colors[color] < 0);
          assert(free.length <= 2, 'Completion needs more than two free colors');
          function complete(position, used) {
            if (position < free.length) {
              for (let color = 0; color < 7; color++) {
                if ((used & (1 << color)) !== 0) continue;
                colors[free[position]] = color;
                complete(position + 1, used | (1 << color));
              }
              return;
            }
            assert(new Set(colors).size === 6, 'Completed colors repeat');
            let row = 0;
            for (let spoke = 0; spoke < 5; spoke++) {
              row = 7 * row + colors[model[order[spoke]][order[5]]];
            }
            assert(flags[omitted][row], 'Completion spoke row absent from source mask');
            result.distinctCompletions++;
          }
          complete(0, occupied);
          result.completionBytes++;
        }
      }
      result.models++;
    }
    result.pages++;
  }
  assert(result.checkedBytes === 831 * 6 * 720, 'Emitted case total');
  assert(result.checkedBytes === result.rejectedBytes + result.completionBytes,
    'Emitted case accounting');
  return result;
}

module.exports = {auditCore};

function auditMutations(inputs, catalogue, files) {
  const results = [];
  for (const original of inputs) {
    const stem = original.id === 4 ? 'CoreFour' : 'CoreTwentyNine';
    const directory = original.id === 4 ? 'core-four-support/' : 'core-twenty-nine-support/';
    const name = directory + stem + 'SupportPage00.lean';
    const page = files.find(file => file.name === name);
    const dataStart = page.body.indexOf('private def data');
    const damagedData = page.body.slice(dataStart).replace(/0x([0-9a-f]+)/,
      (_, hex) => '0x' + hex.slice(0, -2) + '00');
    const aggregateName = stem + 'CatalogueSupport.lean';
    const mutations = [
      {
        name: 'rejection-byte-zero',
        input: original,
        files: files.map(file => file.name === name ?
          {...file, body: page.body.slice(0, dataStart) + damagedData} : file)
      },
      {
        name: 'aggregate-dispatch-offset',
        input: original,
        files: files.map(file => file.name === aggregateName ?
          {...file, body: file.body.replace(
            '.Page00.checked 0 omitted', '.Page00.checked 1 omitted')} : file)
      },
      {
        name: 'required-full-palette-bit',
        input: {...original, supportSource: original.supportSource.replace(
          /(def mask[\s\S]*?)(0x[0-9a-f]+)/,
          (_, head, hex) => head + '0x' + (BigInt(hex) & ~(1n << 6n)).toString(16))},
        files
      }
    ];
    for (const mutation of mutations) {
      let error;
      try {
        auditCore(mutation.input, catalogue, mutation.files);
      } catch (failure) {
        error = String(failure);
      }
      assert(error, 'Corrupted emitted source passed ' + mutation.name);
      results.push({coreId: original.id, mutation: mutation.name, rejected: true, error});
    }
  }
  return results;
}

module.exports.auditMutations = auditMutations;

if (require.main === module) {
  const fs = require('node:fs');
  const path = require('node:path');
  const root = process.argv[2] || '.';
  const read = name => fs.readFileSync(path.join(root, name), 'utf8');
  const catalogue = JSON.parse(read('six-observer-catalogue.json'));
  const definitions = [
    {id: 4, stem: 'CoreFour', directory: 'core-four-support'},
    {id: 29, stem: 'CoreTwentyNine', directory: 'core-twenty-nine-support'}
  ];
  const inputs = definitions.map(core => ({
    id: core.id,
    rowsSource: read(core.stem + 'ObserverRows.lean'),
    supportSource: read(core.stem + 'Support.lean')
  }));
  const files = [];
  for (const core of definitions) {
    const manifest = JSON.parse(read(core.directory + '/manifest.json'));
    for (const page of manifest.pages) files.push({name: page.name, body: read(page.name)});
    const aggregate = core.stem + 'CatalogueSupport.lean';
    files.push({name: aggregate, body: read(aggregate)});
  }
  console.log(JSON.stringify({
    results: inputs.map(input => auditCore(input, catalogue, files)),
    mutations: auditMutations(inputs, catalogue, files),
    nativeLeanStatus: 'PENDING'
  }, null, 2));
}
