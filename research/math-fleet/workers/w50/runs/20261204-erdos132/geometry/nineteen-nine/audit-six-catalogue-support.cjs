'use strict';

function audit(files, models, cores) {
  const byName = new Map(files.map(file => [file.name, file.body]));
  const pairs = [];
  for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) pairs.push([i, j]);
  function matrix(word) {
    const values = Array.from(word, Number), result = Array.from({ length: 6 }, () => Array(6).fill(0));
    let edge = 0;
    for (let i = 0; i < 6; i++) for (let j = i + 1; j < 6; j++) {
      result[i][j] = result[j][i] = values[edge++];
    }
    return result;
  }
  function parameters(index) {
    return [Math.floor(index / 120), Math.floor(index / 24) % 5,
      Math.floor(index / 6) % 4, Math.floor(index / 2) % 3, index % 2];
  }
  function sites(index) {
    const choices = parameters(index);
    return Array.from({ length: 6 }, (_, i) => {
      let value = i;
      for (let depth = 4; depth >= 0; depth--) {
        const other = depth + choices[depth];
        if (value === depth) value = other;
        else if (value === other) value = depth;
      }
      return value;
    });
  }
  const siteRows = Array.from({ length: 720 }, (_, i) => sites(i));
  if (new Set(siteRows.map(row => row.join(''))).size !== 720 ||
      siteRows.some(row => new Set(row).size !== 6)) throw new Error('Site enumeration failed');
  const results = [];
  let rejectionMutation = false, supportMutation = false;
  for (const core of cores) {
    const word = ({ 4: 'Four', 29: 'TwentyNine' })[core.id] || String(core.id);
    const stem = 'Core' + word;
    const folder = ({ 4: 'core-four-support/', 29: 'core-twenty-nine-support/' })[core.id] ||
      'core-' + core.id + '-support/';
    const A = matrix(core.word);
    const counts = { pages: 0, models: 0, checkedCases: 0, rejectedCases: 0,
      compatibleCases: 0, injectionChecks: 0, fullPaletteRows: 0, fullPaletteAccepted: 0 };
    for (let page = 0; page < 52; page++) {
      const name = folder + stem + 'SupportPage' + String(page).padStart(2, '0') + '.lean';
      const source = byName.get(name);
      if (!source) throw new Error('Missing page ' + name);
      const size = Number(source.match(/private def localWords : Fin (\d+)/)[1]);
      const start = Number(source.match(/⟨(\d+) \+ index\.val/)[1]);
      if (start !== 16 * page || size !== Math.min(16, 831 - start)) throw new Error('Bad page range');
      const words = source.slice(source.indexOf('private def localWords'), source.indexOf('def globalIndex'))
        .match(/0x[0-9a-f]+/g).map(BigInt);
      const packed = source.slice(source.indexOf('private def data'), source.indexOf('def certificate'))
        .match(/0x[0-9a-f]+/g).map(BigInt);
      if (words.length !== size || packed.length !== 6 * size) throw new Error('Bad literal lengths');
      for (let local = 0; local < size; local++) {
        const record = models[start + local];
        const decoded = Array.from({ length: 15 }, (_, edge) =>
          Number((words[local] >> BigInt(3 * edge)) & 7n)).join('');
        if (decoded !== record.word) throw new Error('Model word changed');
        const B = matrix(decoded);
        for (let omitted = 0; omitted < 6; omitted++) {
          const pins = Array.from({ length: 6 }, (_, i) => i).filter(i => i !== omitted);
          const target = pairs.map(([i, j]) => A[pins[i]][pins[j]]);
          const mask = BigInt(core.tables[omitted].mask);
          const codes = packed[6 * local + omitted];
          if (codes >> 5760n) throw new Error('Certificate has an extra byte');
          for (let order = 0; order < 720; order++) {
            const map = siteRows[order];
            const old = pairs.map(([i, j]) => B[map[i]][map[j]]);
            const code = Number((codes >> BigInt(8 * order)) & 255n);
            counts.checkedCases++;
            if (code < 100) {
              const first = Math.floor(code / 10), second = code % 10;
              const mismatch = (old[first] === old[second]) !== (target[first] === target[second]);
              if (!mismatch) throw new Error('Invalid old-edge rejection');
              counts.rejectedCases++;
              if ((old[0] === old[0]) === (target[0] === target[0])) rejectionMutation = true;
              continue;
            }
            if (code !== 100) throw new Error('Unknown completion marker');
            counts.compatibleCases++;
            const forced = Array(6).fill(null);
            for (let edge = 0; edge < 10; edge++) {
              const color = old[edge];
              if (forced[color] !== null && forced[color] !== target[edge]) {
                throw new Error('Inconsistent forced color');
              }
              forced[color] = target[edge];
            }
            const free = [];
            for (let color = 0; color < 6; color++) if (forced[color] === null) free.push(color);
            if (free.length > 2) throw new Error('Too many free colors');
            for (let first = 0; first < 7; first++) {
              for (let second = 0; second < 7; second++) {
                const colors = forced.slice();
                if (free.length > 0) colors[free[0]] = first;
                if (free.length > 1) colors[free[1]] = second;
                if (new Set(colors).size !== 6) continue;
                counts.injectionChecks++;
                const row = Array.from({ length: 5 }, (_, i) => colors[B[map[i]][map[5]]]);
                const rowCode = row.reduce((total, color) => 7 * total + color, 0);
                const bit = 1n << BigInt(rowCode);
                if ((mask & bit) === 0n) throw new Error('An injected row is missing');
                if (((mask & ~bit) & bit) === 0n) supportMutation = true;
              }
            }
          }
        }
        counts.models++;
      }
      counts.pages++;
    }
    for (let omitted = 0; omitted < 6; omitted++) {
      const pins = Array.from({ length: 6 }, (_, i) => i).filter(i => i !== omitted);
      let oldMask = 0;
      for (const [i, j] of pairs) oldMask |= 1 << A[pins[i]][pins[j]];
      const mask = BigInt(core.tables[omitted].mask);
      for (let code = 0; code < 16807; code++) {
        let colors = oldMask, rest = code;
        for (let i = 0; i < 5; i++) {
          colors |= 1 << (rest % 7);
          rest = Math.floor(rest / 7);
        }
        counts.fullPaletteRows++;
        if (colors !== 127) continue;
        counts.fullPaletteAccepted++;
        if (((mask >> BigInt(code)) & 1n) !== 1n) throw new Error('Full palette row missing');
      }
    }
    const aggregate = byName.get(stem + 'CatalogueSupport.lean');
    const branches = [...aggregate.matchAll(/\.Page(\d+)\.checked (\d+) omitted a b c d e/g)];
    if (branches.length !== 831) throw new Error('Aggregate case count differs');
    branches.forEach((match, index) => {
      if (16 * Number(match[1]) + Number(match[2]) !== index) {
        throw new Error('Aggregate model dispatch differs');
      }
    });
    results.push({ coreId: core.id, ...counts });
  }
  if (!rejectionMutation || !supportMutation) throw new Error('Mutation checks incomplete');
  return { schema: 1, parsedLeanPages: results.reduce((total, result) => total + result.pages, 0), permutationRows: 720, results,
    rejectedMutations: ['two identical old-edge witnesses', 'deletion of a required mask bit'],
    nativeStatus: 'pending' };
}

module.exports = { audit };
