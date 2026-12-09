'use strict';

function audit() {
  let words = 0;
  let firstZeroChecks = 0;
  let prefixChecks = 0;
  let memberChecks = 0;
  let tenEdgeSixColorWords = 0;
  const counts = [];
  for (let paletteSize = 0; paletteSize <= 6; paletteSize += 1) {
    for (let length = 0; length <= 10; length += 1) {
      const word = new Array(length).fill(0);
      let count = 0;
      function inspect() {
        words += 1;
        count += 1;
        if (length > 0) {
          if (word[0] !== 0) throw new Error('First label is nonzero');
          firstZeroChecks += 1;
        }
        for (let index = 0; index < length; index += 1) {
          const actualPrefix = word.slice(0, index);
          for (let padding = -1; padding < paletteSize; padding += 1) {
            const prefix = padding < 0 ? actualPrefix : actualPrefix.concat(padding);
            const maximum = prefix.reduce((value, color) => Math.max(value, color), 0);
            for (const color of prefix) {
              if (color > maximum) throw new Error('Prefix member exceeds its maximum');
              memberChecks += 1;
            }
            if (word[index] >= Math.min(paletteSize, maximum + 2)) {
              throw new Error('Normalized next label exceeds the prefix bound');
            }
            prefixChecks += 1;
          }
        }
      }
      function extend(index, largest) {
        if (index === length) {
          inspect();
          return;
        }
        for (let label = 0; label <= Math.min(largest + 1, paletteSize - 1); label += 1) {
          word[index] = label;
          extend(index + 1, Math.max(largest, label));
        }
      }
      if (length === 0) inspect();
      else if (paletteSize > 0) extend(1, 0);
      counts.push({ paletteSize, length, words: count });
      if (paletteSize === 6 && length === 10) tenEdgeSixColorWords = count;
    }
  }
  if (tenEdgeSixColorWords !== 109299) throw new Error('Canonical ten-edge count changed');
  return { words, firstZeroChecks, prefixChecks, memberChecks, tenEdgeSixColorWords, counts };
}

module.exports = { audit };
if (typeof require !== 'undefined' && require.main === module) {
  process.stdout.write(JSON.stringify(audit(), null, 2) + '\n');
}
