/* Independent inclusion replay from literal Lean models and masks. */
function auditSixCatalogueSupport(catalogueSource, catalogue, coreInputs) {
  function assert(condition, message) {
    if (!condition) throw Error(message);
  }
  function body(source, name) {
    const declaration = source.indexOf('def ' + name + ' ');
    assert(declaration >= 0, 'Missing definition ' + name);
    const assignment = source.indexOf(':=', declaration);
    assert(assignment >= 0, 'Missing assignment ' + name);
    const first = source.indexOf('[', assignment + 2);
    assert(first >= 0, 'Missing vector body ' + name);
    let depth = 0;
    for (let position = first; position < source.length; position++) {
      if (source[position] === '[') depth++;
      if (source[position] === ']') depth--;
      if (depth === 0) return source.slice(first, position + 1).replaceAll('!', '');
    }
    throw Error('Unclosed vector ' + name);
  }
  function vector(source, name) {
    return JSON.parse(body(source, name));
  }
  function words(source, name) {
    return [...body(source, name).matchAll(/0x[0-9a-f]+/g)].map(match => BigInt(match[0]));
  }
  const ids = vector(catalogueSource, 'catalogueId');
  const packed = words(catalogueSource, 'words');
  assert(ids.length === 831 && packed.length === 831 && catalogue.models.length === 831,
    'Catalogue size');
  assert(new Set(ids).size === 831, 'Duplicate catalogue ID');
  let decodedEdges = 0;
  const colorCounts = {};
  const models = catalogue.models.map((entry, index) => {
    assert(ids[index] === entry.id, 'Catalogue ID mismatch');
    const values = Array.from(entry.word, Number);
    assert(values.length === 15 && values.every(value => value >= 0 && value < 6),
      'Model palette');
    const result = Array.from({length:6}, () => Array(6).fill(0));
    let edge = 0;
    for (let i = 0; i < 6; i++) {
      for (let j = i + 1; j < 6; j++) {
        const decoded = Number((packed[index] >> (3n * BigInt(edge))) & 7n);
        assert(decoded === values[edge], 'Packed model edge mismatch');
        result[i][j] = result[j][i] = decoded;
        edge++;
        decodedEdges++;
      }
    }
    assert(packed[index] >> 45n === 0n, 'Model word overflow');
    const usedColors = new Set(values).size;
    assert(usedColors === entry.colors, 'Model color count');
    colorCounts[usedColors] = (colorCounts[usedColors] || 0) + 1;
    return result;
  });
  const orders = [];
  function enumerateSites(prefix, used) {
    if (prefix.length === 6) {
      orders.push(prefix);
      return;
    }
    for (let value = 0; value < 6; value++) {
      if ((used & (1 << value)) === 0) enumerateSites([...prefix, value], used | (1 << value));
    }
  }
  enumerateSites([], 0);
  assert(orders.length === 720 && new Set(orders.map(row => row.join(''))).size === 720,
    'All site permutations');
  const parameters = new Set();
  for (const order of orders) {
    let rest = order;
    const choices = [];
    while (rest.length > 1) {
      const first = rest[0];
      choices.push(first);
      rest = rest.slice(1).map(value => (value === 0 ? first : value) - 1);
      assert(rest.every(value => value >= 0 && value < rest.length), 'decomposeFin range');
    }
    let rebuilt = [0];
    for (let index = choices.length - 1; index >= 0; index--) {
      const first = choices[index];
      rebuilt = [first, ...rebuilt.map(value => value + 1 === first ? 0 : value + 1)];
    }
    assert(rebuilt.join(',') === order.join(','), 'decomposeFin inverse');
    parameters.add(choices.join(','));
  }
  assert(parameters.size === 720, 'Factoradic parameter coverage');
  const pairs = [];
  for (let i = 0; i < 5; i++) {
    for (let j = i + 1; j < 5; j++) pairs.push([i, j]);
  }
  function digits(code) {
    const row = Array(5);
    for (let index = 4; index >= 0; index--) {
      row[index] = code % 7;
      code = Math.floor(code / 7);
    }
    return row;
  }
  const rows = Array.from({length:16807}, (_, code) => digits(code));
  const results = [];
  for (const input of coreInputs) {
    const core = vector(input.rowsSource, 'core');
    const positions = vector(input.supportSource, 'positions');
    const masks = words(input.supportSource, 'mask');
    assert(core.length === 6 && positions.length === 6 && masks.length === 6,
      'Core and mask dimensions');
    const count = {
      coreId:input.id, checkedCases:0, rejectedCases:0, compatibleCases:0,
      distinctCompletionChecks:0, fullPaletteRowsTested:0, fullPaletteRowsAdmitted:0
    };
    for (let omitted = 0; omitted < 6; omitted++) {
      const pins = [0,1,2,3,4,5].filter(site => site !== omitted);
      assert(pins.join(',') === positions[omitted].join(','), 'Local pin order');
      const frame = pairs.map(([i,j]) => core[pins[i]][pins[j]]);
      const flags = Array.from({length:16807}, (_, code) =>
        ((masks[omitted] >> BigInt(code)) & 1n) === 1n);
      const frameBits = frame.reduce((bits, color) => bits | (1 << color), 0);
      for (let code = 0; code < rows.length; code++) {
        count.fullPaletteRowsTested++;
        const allBits = rows[code].reduce((bits, color) => bits | (1 << color), frameBits);
        if (allBits !== 127) continue;
        assert(flags[code], 'Full seven-color row missing from support');
        count.fullPaletteRowsAdmitted++;
      }
      for (const model of models) {
        for (const order of orders) {
          count.checkedCases++;
          const colorMap = Array(6).fill(-1);
          let used = 0;
          let rejected = false;
          for (let edge = 0; edge < pairs.length; edge++) {
            const [i,j] = pairs[edge];
            const oldColor = model[order[i]][order[j]];
            const targetColor = frame[edge];
            if (colorMap[oldColor] >= 0) {
              if (colorMap[oldColor] !== targetColor) {
                rejected = true;
                break;
              }
            } else {
              if ((used & (1 << targetColor)) !== 0) {
                rejected = true;
                break;
              }
              colorMap[oldColor] = targetColor;
              used |= 1 << targetColor;
            }
          }
          if (rejected) {
            count.rejectedCases++;
            continue;
          }
          count.compatibleCases++;
          const missing = [0,1,2,3,4,5].filter(color => colorMap[color] < 0);
          assert(missing.length <= 2, 'More than two free source colors');
          function complete(index, occupied) {
            if (index < missing.length) {
              for (let color = 0; color < 7; color++) {
                if ((occupied & (1 << color)) !== 0) continue;
                colorMap[missing[index]] = color;
                complete(index + 1, occupied | (1 << color));
              }
              return;
            }
            assert(new Set(colorMap).size === 6, 'Completion injectivity failure');
            let code = 0;
            for (let i = 0; i < 5; i++) {
              code = 7 * code + colorMap[model[order[i]][order[5]]];
            }
            assert(flags[code], 'A compatible embedding has an excluded spoke row');
            count.distinctCompletionChecks++;
          }
          complete(0, used);
        }
      }
    }
    assert(count.checkedCases === 831 * 720 * 6, 'Complete model/permutation/pin coverage');
    assert(count.checkedCases === count.rejectedCases + count.compatibleCases, 'Case accounting');
    results.push(count);
  }
  return {models:831, decodedEdges, colorCounts, sitePermutations:720,
    decomposeFinParameterizations:720, results};
}
module.exports = { auditSixCatalogueSupport };
