/* Finite model audit for the palette extension and site reindexing proof. */
function auditPaletteRefinementModels() {
  function assert(condition, message) {
    if (!condition) throw Error(message);
  }
  let partialEmbeddings = 0;
  let agreementChecks = 0;
  const bySizes = [];
  for (let sourceSize = 0; sourceSize <= 7; sourceSize++) {
    for (let targetSize = sourceSize; targetSize <= 7; targetSize++) {
      let cases = 0;
      for (let subset = 0; subset < 2 ** sourceSize; subset++) {
        const selected = [];
        const sourceRest = [];
        for (let source = 0; source < sourceSize; source++) {
          ((subset & (1 << source)) !== 0 ? selected : sourceRest).push(source);
        }
        const prescribed = [];
        function enumerate(position, usedTargets) {
          if (position < selected.length) {
            for (let target = 0; target < targetSize; target++) {
              if ((usedTargets & (1 << target)) !== 0) continue;
              prescribed[position] = target;
              enumerate(position + 1, usedTargets | (1 << target));
            }
            return;
          }
          const targetRest = [];
          for (let target = 0; target < targetSize; target++) {
            if ((usedTargets & (1 << target)) === 0) targetRest.push(target);
          }
          assert(sourceRest.length <= targetRest.length, 'Complement cardinality');
          const total = Array(sourceSize);
          selected.forEach((source, index) => { total[source] = prescribed[index]; });
          sourceRest.forEach((source, index) => { total[source] = targetRest[index]; });
          assert(total.every(target => target >= 0 && target < targetSize), 'Target range');
          assert(new Set(total).size === sourceSize, 'Total embedding injectivity');
          selected.forEach((source, index) => {
            assert(total[source] === prescribed[index], 'Prescribed agreement');
            agreementChecks++;
          });
          cases++;
          partialEmbeddings++;
        }
        enumerate(0, 0);
      }
      bySizes.push({sourceSize, targetSize, cases});
    }
  }
  let permutations = 0;
  let inverseEdgeChecks = 0;
  for (let size = 0; size <= 7; size++) {
    const site = [];
    function enumerate(position, used) {
      if (position < size) {
        for (let target = 0; target < size; target++) {
          if ((used & (1 << target)) !== 0) continue;
          site[position] = target;
          enumerate(position + 1, used | (1 << target));
        }
        return;
      }
      const inverse = Array(size);
      site.forEach((target, source) => { inverse[target] = source; });
      for (let i = 0; i < size; i++) {
        for (let j = 0; j < size; j++) {
          if (i === j) continue;
          assert(inverse[i] !== inverse[j], 'Inverse distinctness');
          assert(site[inverse[i]] === i && site[inverse[j]] === j, 'Reindexed endpoints');
          inverseEdgeChecks++;
        }
      }
      permutations++;
    }
    enumerate(0, 0);
  }
  return {
    sizes: 'All zero through seven with sourceSize at most targetSize',
    partialEmbeddings,
    prescribedAgreementChecks: agreementChecks,
    bySizes,
    sitePermutations: permutations,
    inverseEdgeChecks
  };
}
module.exports = { auditPaletteRefinementModels };
