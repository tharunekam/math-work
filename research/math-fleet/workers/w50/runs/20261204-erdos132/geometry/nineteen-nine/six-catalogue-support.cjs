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

function emitPages(result, pageSize = 16) {
  if (pageSize !== 16) throw new Error('This emitter uses sixteen-model pages');
  const words = { 4: 'Four', 29: 'TwentyNine' };
  const files = [];
  const manifests = [];
  const packWord = word => '0x' + Array.from(word, Number).reduce(
    (packed, color, i) => packed + (BigInt(color) << BigInt(3 * i)), 0n).toString(16);
  for (const output of result.results) {
    const word = words[output.coreId] || String(output.coreId);
    const stem = 'Core' + word;
    const namespace = 'Erdos132.' + stem + 'CatalogueSupport';
    const folders = { 4: 'core-four-support/', 29: 'core-twenty-nine-support/' };
    const folder = folders[output.coreId] || 'core-' + output.coreId + '-support/';
    const pages = [];
    for (let start = 0; start < result.models.length; start += pageSize) {
      const page = Math.floor(start / pageSize);
      const size = Math.min(pageSize, result.models.length - start);
      const pageName = stem + 'SupportPage' + String(page).padStart(2, '0');
      const pageNamespace = namespace + '.Page' + String(page).padStart(2, '0');
      const data = output.records.slice(start, start + size);
      const source = `import ${stem}CatalogueFrames

namespace ${pageNamespace}

open Erdos132.PatternRestriction Erdos132.ReflectedPattern
open Erdos132.SixCatalogueSupport
open Erdos132.SixObserverCatalogue
open ${namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 150000

private def localWords : Fin ${size} → Nat :=
  ![${result.models.slice(start, start + size).map(record => packWord(record.word)).join(', ')}]

def globalIndex (index : Fin ${size}) : Fin 831 :=
  ⟨${start} + index.val, by have bound := index.isLt; omega⟩

private theorem word_agrees : ∀ index,
    localWords index = words (globalIndex index) := by decide +kernel

private def data : Fin ${size} → Fin 6 → Nat :=
  ![${data.map(record => '![' + record.parts.map(part => part.packed).join(', ') + ']').join(',\n    ')}]

def certificate (index : Fin ${size}) (omitted : Fin 6)
    (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) : Nat :=
  (data index omitted >>> (8 * (120 * a.val + 24 * b.val + 6 * c.val + 2 * d.val + e.val))) % 256

private theorem local_checked : ∀ index omitted a b c d e,
    Check (frame omitted) (Erdos132.${stem}Support.mask omitted)
      (colour (localWords index) : Colouring 6 6) (permutation a b c d e)
      (certificate index omitted a b c d e) := by decide +kernel

theorem checked (index : Fin ${size}) (omitted : Fin 6)
    (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) :
    Check (frame omitted) (Erdos132.${stem}Support.mask omitted)
      (model (globalIndex index)) (permutation a b c d e)
      (certificate index omitted a b c d e) := by
  have result := local_checked index omitted a b c d e
  simpa only [word_agrees index, model] using result

end ${pageNamespace}

#print axioms ${pageNamespace}.checked
`;
      const name = folder + pageName + '.lean';
      files.push({ name, body: source });
      pages.push({
        page, name, module: pageName, namespace: pageNamespace, start, size,
        firstCatalogueId: result.models[start].id,
        lastCatalogueId: result.models[start + size - 1].id,
        export: pageNamespace + '.checked', characters: source.length
      });
    }
    const conditions = pages.map((page, i) => {
      const call = `${page.namespace}.certificate ⟨index.val - ${page.start}, by
      have bound := index.isLt
      omega⟩ omitted a b c d e`;
      if (i === pages.length - 1) return '  else ' + call;
      return (i === 0 ? '  if' : '  else if') + ` h : index.val < ${page.start + page.size} then ` + call;
    }).join('\n');
    const cases = result.models.map((_, index) => {
      const page = pages[Math.floor(index / pageSize)];
      return `  · exact ${page.namespace}.checked ${index - page.start} omitted a b c d e`;
    }).join('\n');
    const aggregate = `${pages.map(page => 'import ' + page.module).join('\n')}

namespace ${namespace}

open Erdos132.PatternRestriction Erdos132.FiveSpokeEncoding
open Erdos132.SixCatalogueSupport Erdos132.SixObserverCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def certificate (index : Fin 831) (omitted : Fin 6)
    (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) : Nat :=
${conditions}

theorem checked : ∀ index omitted a b c d e,
    Check (frame omitted) (Erdos132.${stem}Support.mask omitted)
      (model index) (permutation a b c d e) (certificate index omitted a b c d e) := by
  intro index omitted a b c d e
  fin_cases index
${cases}

theorem model_admitted (omitted : Fin 6) (index : Fin 831) (target : Colouring 6 7)
    (embedding : Embedding (model index) target)
    (old : ∀ edge, label target (edgeLeft edge).castSucc (edgeRight edge).castSucc =
      frame omitted edge) :
    (Erdos132.${stem}Support.mask omitted).testBit
      (encode (fun i => label target i.castSucc 5)).val = true :=
  admits_embedding (frame omitted) (Erdos132.${stem}Support.mask omitted)
    (model index) target (certificate index omitted) (checked index omitted) embedding old

theorem classified_admitted (omitted : Fin 6) (target : Colouring 6 7)
    (classified : Classified target)
    (old : ∀ edge, label target (edgeLeft edge).castSucc (edgeRight edge).castSucc =
      frame omitted edge) :
    (Erdos132.${stem}Support.mask omitted).testBit
      (encode (fun i => label target i.castSucc 5)).val = true := by
  obtain ⟨index, ⟨embedding⟩⟩ := classified
  exact model_admitted omitted index target embedding old

def LocallyCovered (actual : Fin 6 → Fin 7) : Prop :=
  ∀ omitted : Fin 6,
    UsesAll (frame omitted) (fun i => actual (Erdos132.${stem}Support.positions omitted i)) ∨
      Classified (localPattern omitted actual)

theorem supported (actual : Fin 6 → Fin 7) (covered : LocallyCovered actual) :
    ∀ omitted, (Erdos132.${stem}Support.table omitted).Valid actual := by
  intro omitted
  change (fun position => actual (Erdos132.${stem}Support.positions omitted position)) ∈
    Finset.univ.filter (fun row : Fin 5 → Fin 7 =>
      (Erdos132.${stem}Support.mask omitted).testBit (encode row).val = true)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases covered omitted with full | classified
  · exact full_admitted omitted _ full
  · have result := classified_admitted omitted (localPattern omitted actual) classified
      (old_edges omitted actual)
    simpa only [observer_edges omitted actual] using result

end ${namespace}

#print axioms ${namespace}.checked
#print axioms ${namespace}.model_admitted
#print axioms ${namespace}.classified_admitted
#print axioms ${namespace}.supported
`;
    files.push({ name: stem + 'CatalogueSupport.lean', body: aggregate });
    const manifest = {
      schema: 1, coreId: output.coreId, coreWord: output.coreWord,
      counts: output.counts, pageSize, pages,
      aggregate: stem + 'CatalogueSupport.lean',
      exports: ['checked', 'model_admitted', 'classified_admitted', 'supported']
        .map(name => namespace + '.' + name),
      scope: 'All embeddings of the 831 registered six-site models are admitted by the literal local support masks. The full seven-color alternative is handled by the frame module.',
      status: 'Every certificate replayed exactly in JavaScript. Native Lean compilation pending.',
      remaining: 'Physical coverage by the 831 registered patterns is a separate premise.'
    };
    files.push({ name: folder + 'manifest.json', body: JSON.stringify(manifest, null, 2) + '\n' });
    manifests.push(manifest);
  }
  return { files, manifests };
}

function emitFullCatalogue(patterns, retainedModels) {
  if (patterns.length !== 20229 || retainedModels.length !== 831) throw new Error('Unexpected catalogue sizes');
  const packed = patterns.map(word => word.reduce((value, color, index) => {
    if (color < 0 || color >= 6) throw new Error('Color outside six-color palette');
    return value + (BigInt(color) << BigInt(3 * index));
  }, 0n));
  const blocks = [];
  for (let start = 0; start < patterns.length; start += 256) {
    let block = 0n;
    for (let offset = 0; offset < Math.min(256, patterns.length - start); offset++) {
      block |= packed[start + offset] << BigInt(45 * offset);
    }
    blocks.push('0x' + block.toString(16));
  }
  for (let index = 0; index < packed.length; index++) {
    const decoded = (BigInt(blocks[Math.floor(index / 256)]) >> BigInt(45 * (index % 256))) & ((1n << 45n) - 1n);
    if (decoded !== packed[index]) throw new Error('Full-catalogue packing mismatch');
  }
  for (const record of retainedModels) {
    if (patterns[record.id].join('') !== record.word) throw new Error('Retained-model identity mismatch');
  }
  const source = `import SixCataloguePhysical
import SixObserverCatalogue
import ReflectedGramSoundness

namespace Erdos132.SixFullCatalogue

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.PhysicalCatalogueTransport

set_option maxHeartbeats 0
set_option maxRecDepth 150000

private def blocks : Fin 80 → Nat := ![${blocks.join(',\n  ')}]

def words (index : Fin 20229) : Nat :=
  (blocks ⟨index.val / 256, by have bound := index.isLt; omega⟩ >>>
    (45 * (index.val % 256))) % 35184372088832

def model (index : Fin 20229) : Colouring 6 6 :=
  Erdos132.ReflectedPattern.colour (words index)

private theorem retained_bound : ∀ entry : Fin 831,
    SixObserverCatalogue.catalogueId entry < 20229 := by decide +kernel

def retained (entry : Fin 831) : Fin 20229 :=
  ⟨SixObserverCatalogue.catalogueId entry, retained_bound entry⟩

theorem retained_word_agrees : ∀ entry : Fin 831,
    words (retained entry) = SixObserverCatalogue.words entry := by decide +kernel

theorem retained_model (entry : Fin 831) :
    model (retained entry) = SixObserverCatalogue.model entry := by
  simp only [model, SixObserverCatalogue.model, retained_word_agrees entry]

def CoversAmbient (ambient : Finset Plane) : Prop :=
  ∀ pattern : Colouring 6 6, Contains ambient pattern →
    ∃ index : Fin 20229, Nonempty (Embedding (model index) pattern)

/-- Full six-site coverage and the exact omitted-model exclusions imply
coverage by the retained observer catalogue. -/
theorem covers_retained (ambient : Finset Plane) (classified : CoversAmbient ambient)
    (excluded : ∀ index : Fin 20229,
      (∀ entry : Fin 831, retained entry ≠ index) → ¬ Contains ambient (model index)) :
    SixCataloguePhysical.CoversAmbient ambient := by
  classical
  intro pattern actual
  obtain ⟨index, ⟨embedding⟩⟩ := classified pattern actual
  by_cases selected : ∃ entry : Fin 831, retained entry = index
  · obtain ⟨entry, equal⟩ := selected
    subst index
    refine ⟨entry, ⟨?_⟩⟩
    simpa only [retained_model] using embedding
  · have outside : ∀ entry : Fin 831, retained entry ≠ index := by
      intro entry equal
      exact selected ⟨entry, equal⟩
    exact (excluded index outside (restrict embedding actual)).elim

end Erdos132.SixFullCatalogue

#print axioms Erdos132.SixFullCatalogue.retained_word_agrees
#print axioms Erdos132.SixFullCatalogue.retained_model
#print axioms Erdos132.SixFullCatalogue.covers_retained
`;
  return { source, blocks: blocks.length, patterns: patterns.length,
    retainedModels: retainedModels.length, exactRetainedMatches: retainedModels.length };
}

module.exports = { edgePairs, matrix, permutations, witness, completion, check, pack, run, emitPages, emitFullCatalogue };
