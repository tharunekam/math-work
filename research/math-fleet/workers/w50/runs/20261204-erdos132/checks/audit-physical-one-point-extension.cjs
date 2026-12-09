'use strict';

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function matrixFromLean(source) {
  const start = source.indexOf('def core :');
  assert(start >= 0, 'Missing literal core declaration');
  const matrixStart = source.indexOf('![', start);
  let depth = 0;
  let end = matrixStart + 1;
  for (; end < source.length; end++) {
    if (source[end] === '[') depth++;
    if (source[end] === ']' && --depth === 0) break;
  }
  const literal = source.slice(matrixStart, end + 1).replace(/!\[/g, '[');
  return JSON.parse(literal);
}

function packedCore(source) {
  const match = source.match(/def sixCore[\s\S]*?ReflectedPattern\.colour (0x[0-9a-f]+)/);
  assert(match, 'Missing packed six-site core');
  return BigInt(match[1]);
}

function digit(word, n, i, j) {
  const a = Math.min(i, j);
  const b = Math.max(i, j);
  const index = a * (2 * n - a - 1) / 2 + b - a - 1;
  return Number((word >> BigInt(3 * index)) & 7n);
}

function joined(n, core, spokes, i, j) {
  if (i < n) return j < n ? core(i, j) : spokes(i);
  return j < n ? spokes(j) : 0;
}

function audit(sources) {
  const result = {
    packedCoreEdges: 0,
    upperOnePointEdges: 0,
    upperTwoPointEdges: 0,
    indexedSiteChecks: 0,
    core29ExtensionEdges: 0,
    core4DoubleExtensionEdges: 0,
    sevenSiteDeletionChecks: 0,
    paletteInjections: 0,
    normalizedCoreLabels: 0,
    normalizedSpokeLabels: 0
  };

  for (const [consumer, rows] of [
    ['CoreFourCataloguePair.lean', 'CoreFourObserverRows.lean'],
    ['CoreTwentyNineCatalogueObserver.lean', 'CoreTwentyNineObserverRows.lean']
  ]) {
    const matrix = matrixFromLean(sources[rows]);
    const word = packedCore(sources[consumer]);
    assert(matrix.length === 6 && matrix.every(row => row.length === 6), 'Core dimensions');
    for (let i = 0; i < 6; i++) {
      for (let j = i + 1; j < 6; j++) {
        assert(digit(word, 6, i, j) < 6, 'Core color lies outside Fin 6');
        assert(digit(word, 6, i, j) === matrix[i][j], 'Packed core disagreement');
        result.packedCoreEdges++;
      }
    }
  }

  for (let n = 0; n <= 12; n++) {
    const core = (i, j) => 'core(' + i + ',' + j + ')';
    const left = i => 'left(' + i + ')';
    const right = i => 'right(' + i + ')';
    const first = (i, j) => joined(n, core, left, i, j);
    const second = (i, j) => joined(n + 1, first, right, i, j);
    const points = Array.from({length: n + 1}, (_, i) => i < n ? 'old' + i : 'extra');
    assert(new Set(points).size === n + 1, 'Indexed extension has repeated sites');
    result.indexedSiteChecks += n + 1;
    for (let i = 0; i < n + 1; i++) {
      for (let j = i + 1; j < n + 1; j++) {
        const expected = j < n ? core(i, j) : left(i);
        assert(first(i, j) === expected, 'One-point upper-edge mismatch');
        result.upperOnePointEdges++;
      }
    }
    for (let i = 0; i < n + 2; i++) {
      for (let j = i + 1; j < n + 2; j++) {
        const expected = j < n ? core(i, j) :
          j === n ? left(i) : right(i);
        assert(second(i, j) === expected, 'Two-point upper-edge mismatch');
        result.upperTwoPointEdges++;
      }
    }
  }

  const rows29 = matrixFromLean(sources['CoreTwentyNineObserverRows.lean']);
  const rows4 = matrixFromLean(sources['CoreFourObserverRows.lean']);
  const left = i => 'left' + i;
  const right = i => 'right' + i;
  const first29 = (i, j) => joined(6, (a, b) => rows29[a][b], left, i, j);
  const first4 = (i, j) => joined(6, (a, b) => rows4[a][b], left, i, j);
  const second4 = (i, j) => joined(7, first4, right, i, j);
  for (let i = 0; i < 7; i++) {
    for (let j = i + 1; j < 7; j++) {
      const expected = j < 6 ? rows29[i][j] : left(i);
      assert(first29(i, j) === expected, 'Core29 extension mismatch');
      result.core29ExtensionEdges++;
    }
  }
  for (let i = 0; i < 8; i++) {
    for (let j = i + 1; j < 8; j++) {
      const expected = i < 6 ?
        (j < 6 ? rows4[i][j] : j === 6 ? left(i) : right(i)) : right(6);
      assert(second4(i, j) === expected, 'Core4 double extension mismatch');
      result.core4DoubleExtensionEdges++;
    }
  }
  for (let omitted = 0; omitted < 8; omitted++) {
    const indices = Array.from({length: 8}, (_, i) => i).filter(i => i !== omitted);
    assert(indices.length === 7 && new Set(indices).size === 7, 'Deletion cardinality');
    assert(indices.every(i => i >= 0 && i < 8), 'Deletion escaped the board');
    result.sevenSiteDeletionChecks++;
  }

  for (let b = 0; b <= 8; b++) {
    for (let a = 0; a <= b; a++) {
      const used = Array(b).fill(false);
      const embedding = [];
      function enumerate() {
        if (embedding.length < a) {
          for (let target = 0; target < b; target++) {
            if (used[target]) continue;
            used[target] = true;
            embedding.push(target);
            enumerate();
            embedding.pop();
            used[target] = false;
          }
          return;
        }
        result.paletteInjections++;
        const permutation = Array(b);
        for (let i = 0; i < a; i++) permutation[embedding[i]] = i;
        const remainder = Array.from({length: b}, (_, i) => i).filter(i => !used[i]);
        for (let i = 0; i < remainder.length; i++) {
          permutation[remainder[i]] = b - i - 1;
        }
        assert(new Set(permutation).size === b, 'Standardization is not bijective');
        const inverse = Array(b);
        for (let i = 0; i < b; i++) inverse[permutation[i]] = i;
        const values = Array.from({length: b}, (_, i) => 'value' + i);
        const normalized = i => values[inverse[i]];
        for (let i = 0; i < a; i++) {
          assert(permutation[embedding[i]] === i, 'Initial-label agreement');
          assert(normalized(i) === values[embedding[i]], 'Old palette value changed');
          result.normalizedCoreLabels++;
        }
        for (let color = 0; color < b; color++) {
          assert(normalized(permutation[color]) === values[color], 'Spoke value changed');
          result.normalizedSpokeLabels++;
        }
      }
      enumerate();
    }
  }
  return result;
}

module.exports = {audit};
if (require.main === module) {
  const fs = require('node:fs');
  const path = require('node:path');
  const root = process.argv[2] || '.';
  const names = ['CoreFourCataloguePair.lean', 'CoreTwentyNineCatalogueObserver.lean',
    'CoreFourObserverRows.lean', 'CoreTwentyNineObserverRows.lean'];
  const sources = Object.fromEntries(names.map(name =>
    [name, fs.readFileSync(path.join(root, name), 'utf8')]));
  console.log(JSON.stringify(audit(sources), null, 2));
}
