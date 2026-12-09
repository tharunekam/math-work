'use strict';

function normalize(word, paletteSize) {
  const firstPositions = [];
  const seen = new Set();
  for (let index = 0; index < word.length; index += 1) {
    const color = word[index];
    if (!Number.isInteger(color) || color < 0 || color >= paletteSize) {
      throw new Error('Invalid color');
    }
    if (!seen.has(color)) {
      seen.add(color);
      firstPositions.push(index);
    }
  }
  const oldColors = firstPositions.map(index => word[index]);
  for (let color = 0; color < paletteSize; color += 1) {
    if (!seen.has(color)) oldColors.push(color);
  }
  const permutation = new Array(paletteSize);
  oldColors.forEach((color, index) => { permutation[color] = index; });
  return { firstPositions, permutation, word: word.map(color => permutation[color]) };
}

function verify(word, paletteSize, result) {
  const permutation = result.permutation;
  if (permutation.length !== paletteSize ||
      new Set(permutation).size !== paletteSize ||
      permutation.some(value => value < 0 || value >= paletteSize)) {
    throw new Error('Palette map is not a permutation');
  }
  let witnessChecks = 0;
  for (let index = 0; index < word.length; index += 1) {
    const label = permutation[word[index]];
    for (let smaller = 0; smaller < label; smaller += 1) {
      let found = false;
      for (let previous = 0; previous < index; previous += 1) {
        if (permutation[word[previous]] === smaller) {
          found = true;
          break;
        }
      }
      if (!found) throw new Error('Missing strictly earlier color');
      witnessChecks += 1;
    }
  }
  return witnessChecks;
}

function enumerateWords(length, paletteSize, visit) {
  const word = new Array(length).fill(0);
  function recurse(index) {
    if (index === length) {
      visit(word);
      return;
    }
    for (let color = 0; color < paletteSize; color += 1) {
      word[index] = color;
      recurse(index + 1);
    }
  }
  recurse(0);
}

function audit() {
  let words = 0;
  let witnessChecks = 0;
  const perPalette = [];
  for (let paletteSize = 0; paletteSize <= 6; paletteSize += 1) {
    let paletteWords = 0;
    for (let length = 0; length <= 7; length += 1) {
      enumerateWords(length, paletteSize, word => {
        const result = normalize(word, paletteSize);
        witnessChecks += verify(word, paletteSize, result);
        const renormalized = normalize(result.word, paletteSize);
        if (JSON.stringify(renormalized.word) !== JSON.stringify(result.word)) {
          throw new Error('Normalization is not idempotent');
        }
        words += 1;
        paletteWords += 1;
      });
    }
    perPalette.push({ paletteSize, words: paletteWords });
  }

  const countsByUsedColors = new Array(7).fill(0);
  const word = new Array(10).fill(0);
  let canonicalWitnessChecks = 0;
  function canonical(index, maximum) {
    if (index === word.length) {
      countsByUsedColors[maximum + 1] += 1;
      const identity = Array.from({ length: 6 }, (_, color) => color);
      canonicalWitnessChecks += verify(word, 6, { permutation: identity });
      const result = normalize(word, 6);
      if (JSON.stringify(result.word) !== JSON.stringify(word)) {
        throw new Error('Restricted-growth word changed under normalization');
      }
      return;
    }
    for (let color = 0; color <= Math.min(maximum + 1, 5); color += 1) {
      word[index] = color;
      canonical(index + 1, Math.max(maximum, color));
    }
  }
  canonical(1, 0);

  const stirling = Array.from({ length: 11 }, () => new Array(11).fill(0));
  stirling[0][0] = 1;
  for (let length = 1; length <= 10; length += 1) {
    for (let blocks = 1; blocks <= length; blocks += 1) {
      stirling[length][blocks] =
        stirling[length - 1][blocks - 1] + blocks * stirling[length - 1][blocks];
    }
  }
  let weightedRawWords = 0;
  let fallingFactorial = 1;
  for (let used = 1; used <= 6; used += 1) {
    fallingFactorial *= 7 - used;
    if (countsByUsedColors[used] !== stirling[10][used]) {
      throw new Error('Independent Stirling count disagrees');
    }
    weightedRawWords += fallingFactorial * countsByUsedColors[used];
  }
  const normalizedWords = countsByUsedColors.reduce((sum, count) => sum + count, 0);
  if (normalizedWords !== 109299 || weightedRawWords !== 6 ** 10) {
    throw new Error('Five-site color-word coverage count failed');
  }

  let mutationsRejected = 0;
  for (const mutant of [
    { word: [2], size: 3, permutation: [0, 1, 2] },
    { word: [1, 0], size: 3, permutation: [0, 1, 2] },
    { word: [2, 0, 1], size: 3, permutation: [0, 0, 1] }
  ]) {
    try {
      verify(mutant.word, mutant.size, { permutation: mutant.permutation });
    } catch {
      mutationsRejected += 1;
    }
  }
  if (mutationsRejected !== 3) throw new Error('A malformed normalization was accepted');
  return {
    words, witnessChecks, perPalette, normalizedWords, countsByUsedColors,
    canonicalWitnessChecks, weightedRawWords, mutationsRejected
  };
}

module.exports = { normalize, verify, audit };
if (typeof require !== 'undefined' && require.main === module) {
  process.stdout.write(JSON.stringify(audit(), null, 2) + '\n');
}
