"use strict";

function run() {
  const receipt = {
    runtime: "OpenAI code-mode V8",
    maximum_target_size: 8,
    size_pairs: 0,
    injections: 0,
    empty_source_injections: 0,
    prescribed_values_checked: 0,
    inverse_values_checked: 0,
    failures: []
  };

  for (let targetSize = 0; targetSize <= receipt.maximum_target_size; targetSize += 1) {
    for (let sourceSize = 0; sourceSize <= targetSize; sourceSize += 1) {
      receipt.size_pairs += 1;
      const embedding = [];
      const used = Array(targetSize).fill(false);

      function checkEmbedding() {
        const permutation = Array(targetSize).fill(-1);
        for (let index = 0; index < sourceSize; index += 1) {
          permutation[embedding[index]] = index;
        }
        let nextTarget = sourceSize;
        for (let label = 0; label < targetSize; label += 1) {
          if (!used[label]) {
            permutation[label] = nextTarget;
            nextTarget += 1;
          }
        }

        receipt.injections += 1;
        if (sourceSize === 0) receipt.empty_source_injections += 1;
        const inverse = Array(targetSize).fill(-1);
        for (let label = 0; label < targetSize; label += 1) {
          const value = permutation[label];
          if (value < 0 || value >= targetSize || inverse[value] !== -1) {
            throw new Error("Completion failed to be a permutation");
          }
          inverse[value] = label;
        }
        for (let index = 0; index < sourceSize; index += 1) {
          receipt.prescribed_values_checked += 1;
          receipt.inverse_values_checked += 1;
          if (permutation[embedding[index]] !== index || inverse[index] !== embedding[index]) {
            throw new Error("Prescribed inverse was changed by completion");
          }
        }
      }

      function enumerate() {
        if (embedding.length === sourceSize) {
          checkEmbedding();
          return;
        }
        for (let label = 0; label < targetSize; label += 1) {
          if (!used[label]) {
            used[label] = true;
            embedding.push(label);
            enumerate();
            embedding.pop();
            used[label] = false;
          }
        }
      }

      enumerate();
    }
  }

  return receipt;
}

module.exports = { run };
if (require.main === module) {
  process.stdout.write(JSON.stringify(run(), null, 2) + "\n");
}
