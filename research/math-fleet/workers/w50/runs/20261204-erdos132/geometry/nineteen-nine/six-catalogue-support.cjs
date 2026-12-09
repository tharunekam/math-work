'use strict';

const edgePairs = [];
for (let i = 0; i < 5; i++) {
  for (let j = i + 1; j < 5; j++) edgePairs.push([i, j]);
}

function matrix(word) {
  const values = Array.from(word, Number);
  if (values.length !== 15 || values.some(value => !Number.isInteger(value) || value < 0 || value >= 6)) {
    throw new Error('Expected a fifteen-edge six-color word');
  }
  const result = Array.from({ length: 6 }, () => Array(6).fill(0));
  let edge = 0;
  for (let i = 0; i < 6; i++) {
    for (let j = i + 1; j < 6; j++) {
      result[i][j] = result[j][i] = values[edge++];
    }
  }
  return result;
}

function extendPermutation(first, rest) {
  return [first, ...rest.map(value => {
    const lifted = value + 1;
    return lifted === first ? 0 : lifted;
  })];
}

function permutations() {
  const rows = [];
  for (let a = 0; a < 6; a++) {
    for (let b = 0; b < 5; b++) {
      for (let c = 0; c < 4; c++) {
        for (let d = 0; d < 3; d++) {
          for (let e = 0; e < 2; e++) {
            const sites = extendPermutation(a, extendPermutation(b,
              extendPermutation(c, extendPermutation(d, extendPermutation(e, [0])))));
            rows.push({ parameters: [a, b, c, d, e], sites });
          }
        }
      }
    }
  }
  if (new Set(rows.map(row => row.sites.join(''))).size !== 720) {
    throw new Error('Permutation parameterization is incomplete');
  }
  return rows;
}

function oldColours(model, sites) {
  return edgePairs.map(([i, j]) => model[sites[i]][sites[j]]);
}

function witness(frame, old) {
  for (let first = 0; first < 10; first++) {
    for (let second = first + 1; second < 10; second++) {
      if ((old[first] === old[second]) !== (frame[first] === frame[second])) {
        return 10 * first + second;
      }
    }
  }
  return 100;
}

function completion(old) {
  const missing = Array.from({ length: 6 }, (_, color) => color).filter(color => !old.includes(color));
  if (missing.length > 2) throw new Error('More than two free source colors');
  const freeColours = [missing[0] ?? 0, missing[1] ?? 0];
  const bindings = Array.from({ length: 6 }, (_, color) => {
    const edge = old.indexOf(color);
    return edge >= 0 ? edge : color === freeColours[0] ? 10 : 11;
  });
  return { bindings, freeColours };
}

function check(frame, mask, model, sites, certificate) {
  const old = oldColours(model, sites);
  if (certificate < 100) {
    const first = Math.floor(certificate / 10) % 10;
    const second = certificate % 10;
    return {
      ok: (old[first] === old[second]) !== (frame[first] === frame[second]),
      rejected: true,
      injections: 0
    };
  }
  const data = completion(old);
  for (let color = 0; color < 6; color++) {
    const binding = data.bindings[color];
    const source = binding < 10 ? old[binding] : data.freeColours[binding - 10];
    if (source !== color) return { ok: false, rejected: false, reason: 'binding' };
  }
  let injections = 0;
  const codes = new Set();
  for (let first = 0; first < 7; first++) {
    for (let second = 0; second < 7; second++) {
      const free = [first, second];
      const colors = data.bindings.map(binding => binding < 10 ? frame[binding] : free[binding - 10]);
      if (new Set(colors).size !== 6) continue;
      injections++;
      const row = Array.from({ length: 5 }, (_, i) => colors[model[sites[i]][sites[5]]]);
      const code = row.reduce((total, color) => 7 * total + color, 0);
      codes.add(code);
      if (((mask >> BigInt(code)) & 1n) !== 1n) {
        return { ok: false, rejected: false, reason: 'mask', row, code, colors };
      }
    }
  }
  return { ok: true, rejected: false, injections, codes: [...codes] };
}

function pack(codes) {
  return '0x' + codes.slice().reverse().map(code => code.toString(16).padStart(2, '0')).join('');
}

function run(models, cores) {
  const permutationsList = permutations();
  const modelMatrices = models.map(record => matrix(record.word));
  const results = [];
  for (const core of cores) {
    const coreMatrix = matrix(core.word);
    const records = [];
    const counts = {
      models: models.length, permutations: 720, omittedPins: 6,
      checkedCases: 0, rejectedCases: 0, compatibleCases: 0, injectionChecks: 0
    };
    for (let index = 0; index < models.length; index++) {
      const model = modelMatrices[index];
      const parts = [];
      for (let omitted = 0; omitted < 6; omitted++) {
        const pins = Array.from({ length: 6 }, (_, i) => i).filter(i => i !== omitted);
        const frame = edgePairs.map(([i, j]) => coreMatrix[pins[i]][pins[j]]);
        const mask = BigInt(core.tables[omitted].mask);
        if (JSON.stringify(pins) !== JSON.stringify(core.tables[omitted].positions)) {
          throw new Error('Local site order differs from the support table');
        }
        const codes = [];
        const compatible = [];
        for (let order = 0; order < permutationsList.length; order++) {
          const sites = permutationsList[order].sites;
          const certificate = witness(frame, oldColours(model, sites));
          const checked = check(frame, mask, model, sites, certificate);
          if (!checked.ok) {
            throw new Error(JSON.stringify({ core: core.id, model: models[index].id,
              omitted, order, certificate, checked }));
          }
          counts.checkedCases++;
          counts.rejectedCases += Number(checked.rejected);
          counts.compatibleCases += Number(!checked.rejected);
          counts.injectionChecks += checked.injections;
          if (!checked.rejected) compatible.push({ order, ...checked });
          codes.push(certificate);
        }
        const packed = pack(codes);
        const integer = BigInt(packed);
        for (let order = 0; order < codes.length; order++) {
          if (Number((integer >> BigInt(8 * order)) & 255n) !== codes[order]) {
            throw new Error('Packed certificate mismatch');
          }
        }
        parts.push({ packed, compatible });
      }
      records.push({ index, catalogueId: models[index].id, parts });
    }
    results.push({ coreId: core.id, coreWord: core.word, counts, records });
  }
  return { schema: 1, models, permutationOrder: permutationsList, results };
}

module.exports = { edgePairs, matrix, permutations, witness, completion, check, pack, run };
