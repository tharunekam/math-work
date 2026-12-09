'use strict';

const SOURCE_COMMIT = '643ff401105dab1252552d2b6ceadea53df7366a';
const INDEX_COMMIT = 'a2f643336b2dc31323798b32ee0a3b3128ad28ef';
const RUNNER_COMMIT = '73c37be8bf6a88e59dbc98b9d2fb17cb26f2020b';

function createRunner(bundleSource, externalRequire = require) {
  const holder = { exports: {} };
  const expose = '\nmodule.exports.solver = solver; module.exports.bundle = BUNDLE;\n';
  Function('module', 'exports', 'require', bundleSource + expose)(
    holder, holder.exports, externalRequire
  );
  const { solver, bundle } = holder.exports;
  if (bundle.sourceCommit !== SOURCE_COMMIT || bundle.indexCommit !== INDEX_COMMIT ||
      bundle.book.generation !== 2 || bundle.book.patternIds.length !== 537) {
    throw Error('Unexpected pinned source or hereditary index');
  }

  function patternFor(id) {
    const pattern = bundle.patterns[id];
    if (!Number.isInteger(id) || !pattern) {
      throw Error('Unlisted six-core ID ' + id);
    }
    return pattern;
  }

  function runPart(id, first) {
    const pattern = patternFor(id);
    if (!Number.isInteger(first) || first < 0 || first >= 7) {
      throw Error('Root-spoke range must start between zero and six');
    }
    return {
      id,
      sourceCommit: SOURCE_COMMIT,
      indexCommit: INDEX_COMMIT,
      runnerCommit: RUNNER_COMMIT,
      record: solver.sliceSix(pattern, first, first + 1, bundle.book)
    };
  }

  function finish(id, completedParts) {
    const pattern = patternFor(id);
    if (completedParts.length !== 7) {
      throw Error('Exactly seven completed root-spoke ranges are required');
    }
    const parts = [...completedParts].sort((a, b) => a.record.first - b.record.first);
    const common = ['word', 'q', 'order', 'base', 'automorphisms',
      'maximumSpectrumDimension', 'strategy', 'hereditarySix', 'indexGeneration',
      'allNineSixSubsetsChecked'];
    for (let first = 0; first < 7; first++) {
      const part = parts[first];
      if (part.id !== id || part.sourceCommit !== SOURCE_COMMIT ||
          part.indexCommit !== INDEX_COMMIT || part.runnerCommit !== RUNNER_COMMIT ||
          part.record.first !== first || part.record.last !== first + 1 ||
          part.record.word !== pattern.join('') || part.record.hereditarySix !== 537 ||
          part.record.indexGeneration !== 2 || !part.record.allNineSixSubsetsChecked) {
        throw Error('Incomplete or inconsistent root-spoke range ' + first);
      }
      for (const key of common) {
        if (JSON.stringify(part.record[key]) !== JSON.stringify(parts[0].record[key])) {
          throw Error('Range metadata differs for ' + key);
        }
      }
    }
    const records = parts.map(part => part.record);
    const nodes = Array(7).fill(0);
    const leaves = {};
    for (const record of records) {
      record.nodes.forEach((count, depth) => { nodes[depth] += count; });
      for (const [kind, count] of Object.entries(record.leaves)) {
        leaves[kind] = (leaves[kind] || 0) + count;
      }
    }
    const record = {
      ...records[0],
      first: 0,
      last: 7,
      finite: records.flatMap(part => part.finite),
      generic: [...new Set(records.flatMap(part => part.generic))],
      nodes,
      leaves,
      partition: {
        kind: 'root-spoke ranges',
        ranges: records.map(part => [part.first, part.last]),
        complete: true,
        finiteSpectra: 'All range records are concatenated, including repeated spectra.'
      }
    };
    const joint = solver.joinAlgebraic(pattern, records, bundle.book);
    const grades = record.finite.concat(joint.finite).flatMap(spectrum => spectrum.grades);
    return {
      id,
      word: pattern.join(''),
      first: 0,
      last: 7,
      hereditarySix: 537,
      indexGeneration: 2,
      maximumSpectrumDimension: 12,
      record,
      joint,
      words: [...new Set(grades.flatMap(grade => grade.words || []).concat(joint.words))],
      open: grades.filter(grade => grade.open ||
        (!grade.empty && !Array.isArray(grade.words))),
      sourceCommit: SOURCE_COMMIT,
      indexCommit: INDEX_COMMIT,
      runnerCommit: RUNNER_COMMIT
    };
  }

  return { runPart, finish, sourceCommit: SOURCE_COMMIT, indexCommit: INDEX_COMMIT };
}

module.exports = { createRunner };
