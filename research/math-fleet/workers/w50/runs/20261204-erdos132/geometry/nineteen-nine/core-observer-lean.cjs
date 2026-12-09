'use strict';

function emit(census, certificates, templates) {
  const gram = require('./gram-span-certificates.cjs');
  const spectrum = require('./spectrum-target-lean.cjs');
  const id = census.core.id;
  const stem = 'Core' + id;
  const namespace = 'Erdos132.' + stem;
  const entryNamespace = namespace + 'ObserverEntries';
  const cubicNamespace = namespace + 'SingleGram';
  const higherNamespace = namespace + 'HigherGram';
  const folder = 'core-' + id + '-gram/';
  const profiles = census.profiles;
  const targets = census.targets;
  const vector = values => '![' + values.join(', ') + ']';
  const packWord = word => '0x' + Array.from(word, Number).reduce(
    (packed, color, index) => packed + (BigInt(color) << BigInt(3 * index)), 0n).toString(16);
  const matrix = Array.from({length: 6}, () => Array(6).fill(0));
  let cursor = 0;
  for (let i = 0; i < 6; i++) {
    for (let j = i + 1; j < 6; j++) {
      matrix[i][j] = matrix[j][i] = Number(census.core.word[cursor++]);
    }
  }
  const extend = profile => {
    const values = [];
    for (let i = 0; i < 7; i++) {
      for (let j = i + 1; j < 7; j++) values.push(j === 6 ? Number(profile[i]) : matrix[i][j]);
    }
    return values.join('');
  };
  const action = (profile, symmetry) => {
    const result = Array(6);
    for (let i = 0; i < 6; i++) result[symmetry.pins[i]] = symmetry.colors[Number(profile[i])];
    return result.join('');
  };
  const choices = [];
  const sites = [];
  const colors = [];
  let directedEdgesChecked = 0;
  for (const profile of profiles) {
    const canonical = census.group.map(symmetry => action(profile, symmetry)).sort()[0];
    const choice = targets.indexOf(canonical);
    if (choice < 0) throw new Error('Missing target for ' + profile);
    const symmetry = census.group.find(candidate => action(canonical, candidate) === profile);
    if (!symmetry) throw new Error('Missing inverse symmetry for ' + profile);
    const site = symmetry.pins.concat(6);
    const color = symmetry.colors;
    if (new Set(site).size !== 7 || new Set(color).size !== 7) throw new Error('Noninjective symmetry');
    const edge = (row, i, j) => i === 6 ? Number(row[j]) : j === 6 ? Number(row[i]) : matrix[i][j];
    for (let i = 0; i < 7; i++) {
      for (let j = 0; j < 7; j++) {
        if (i === j) continue;
        if (edge(profile, site[i], site[j]) !== color[edge(canonical, i, j)]) {
          throw new Error('Symmetry edge mismatch');
        }
        directedEdgesChecked++;
      }
    }
    choices.push(choice);
    sites.push(site);
    colors.push(color);
  }
  const cubic = certificates.cubicCertificates;
  const higher = certificates.higherDegreeCertificates;
  const certificateByProfile = new Map();
  for (const record of cubic) {
    const profile = record.observerSpokes.join('');
    if (record.certificate.word !== extend(profile) || !gram.verifyCertificate(record.certificate)) {
      throw new Error('Invalid cubic certificate for ' + profile);
    }
    certificateByProfile.set(profile, cubicNamespace + '.Core' + id + 'Spokes' + profile);
  }
  for (const record of higher) {
    const profile = record.name.slice('Spokes'.length);
    if (record.word !== extend(profile) || !gram.verifyTarget(record, record.nonzeroFactors)) {
      throw new Error('Invalid higher certificate for ' + profile);
    }
    certificateByProfile.set(profile, higherNamespace + '.' + record.name);
  }
  if (certificateByProfile.size !== targets.length || targets.some(profile => !certificateByProfile.has(profile))) {
    throw new Error('Incomplete algebraic target coverage');
  }
  const files = [];
  const pages = [];
  for (let start = 0; start < cubic.length; start += 8) {
    const selected = cubic.slice(start, start + 8);
    const pageName = stem + 'SingleGramPage' + String(start / 8).padStart(2, '0');
    const output = gram.emitLean(selected, cubicNamespace);
    files.push({name: folder + pageName + '.lean', body: output.source});
    pages.push({module: pageName, name: folder + pageName + '.lean', exports: output.exports,
      profiles: selected.map(record => record.observerSpokes.join(''))});
  }
  const higherPages = [];
  for (let start = 0; start < higher.length; start += 8) {
    const selected = higher.slice(start, start + 8);
    const pageName = stem + 'HigherGramPage' + String(start / 8).padStart(2, '0');
    const output = spectrum.emit(selected, higherNamespace);
    files.push({name: folder + pageName + '.lean', body: output.source});
    pages.push({module: pageName, name: folder + pageName + '.lean', exports: output.exports,
      profiles: selected.map(record => record.name.slice('Spokes'.length))});
    higherPages.push(pageName);
  }
  const exclusionsModule = stem + 'HigherExclusions';
  const exclusions = `import PatternRestriction
${higherPages.map(name => 'import ' + name).join('\n')}

namespace ${higherNamespace}

open Erdos132.PatternRestriction Erdos132.ReflectedPattern

${higher.map(record => `theorem ${record.name}.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) ${packWord(record.word)}) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := ${record.name}.forced p injective x distinct measured
  norm_num at impossible

#print axioms ${record.name}.no_realization
`).join('\n')}
end ${higherNamespace}
`;
  files.push({name: folder + exclusionsModule + '.lean', body: exclusions});
  const rows = `import PatternRestriction
import ReflectedGramSoundness

namespace ${entryNamespace}

open Erdos132.PlanarGram Erdos132.ReflectedPattern Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def targetWord : Fin ${targets.length} → Nat := ${vector(targets.map(profile => packWord(extend(profile))))}
def entryWord : Fin ${profiles.length} → Nat := ${vector(profiles.map(profile => packWord(extend(profile))))}
def choice : Fin ${profiles.length} → Fin ${targets.length} := ${vector(choices)}

def targets (i : Fin ${targets.length}) : Colouring 7 7 := colour (targetWord i)
def entries (i : Fin ${profiles.length}) : Colouring 7 7 := colour (entryWord i)

def siteMap : Fin ${profiles.length} → Fin 7 → Fin 7 := ${vector(sites.map(vector))}
def colorMap : Fin ${profiles.length} → Fin 7 → Fin 7 := ${vector(colors.map(vector))}

private theorem site_injective : ∀ entry, Function.Injective (siteMap entry) := by
  decide +kernel

private theorem color_injective : ∀ entry, Function.Injective (colorMap entry) := by
  decide +kernel

private theorem edge_agrees : ∀ entry : Fin ${profiles.length}, ∀ i j : Fin 7, i ≠ j →
    label (entries entry) (siteMap entry i) (siteMap entry j) =
      colorMap entry (label (targets (choice entry)) i j) := by
  decide +kernel

def embedding (entry : Fin ${profiles.length}) :
    Embedding (targets (choice entry)) (entries entry) where
  site := ⟨siteMap entry, site_injective entry⟩
  colour := ⟨colorMap entry, color_injective entry⟩
  edges := edge_agrees entry

def profiles : Fin ${profiles.length} → Fin 6 → Fin 7 :=
  ${vector(profiles.map(profile => vector(Array.from(profile, Number))))}

def core : Fin 6 → Fin 6 → Fin 7 := ${vector(matrix.map(vector))}

def joined (spokes : Fin 6 → Fin 7) (i j : Fin 7) : Fin 7 :=
  if hi : i.val < 6 then
    if hj : j.val < 6 then core ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else spokes ⟨i.val, hi⟩
  else if hj : j.val < 6 then spokes ⟨j.val, hj⟩
  else 0

theorem entry_agrees : ∀ entry : Fin ${profiles.length}, ∀ i j : Fin 7, i < j →
    entries entry i j = joined (profiles entry) i j := by decide +kernel

end ${entryNamespace}

#print axioms ${entryNamespace}.embedding
#print axioms ${entryNamespace}.entry_agrees
`;
  files.push({name: stem + 'ObserverRows.lean', body: rows});
  const entryCover = `import PhysicalCatalogueTransport
${pages.filter(page => page.module.includes('SingleGram')).map(page => 'import ' + page.module).join('\n')}
import ${exclusionsModule}
import ${stem}ObserverRows

namespace ${entryNamespace}

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport

theorem targets_excluded (board : Finset Plane) :
    ∀ index : Fin ${targets.length}, ¬ Contains board (targets index) := by
  intro index
  fin_cases index
${targets.map(profile => `  · intro actual
    exact ${certificateByProfile.get(profile)}.no_realization (realizable actual)`).join('\n')}

theorem entries_excluded (board : Finset Plane) (entry : Fin ${profiles.length}) :
    ¬ Contains board (entries entry) := by
  intro actual
  exact targets_excluded board (choice entry)
    (Erdos132.PhysicalCatalogueTransport.restrict (embedding entry) actual)

end ${entryNamespace}

#print axioms ${entryNamespace}.targets_excluded
#print axioms ${entryNamespace}.entries_excluded
`;
  files.push({name: stem + 'ObserverEntries.lean', body: entryCover});
  if (!templates.support.includes('Fin 208') || !templates.support.includes('CoreTwentyNine')) {
    throw new Error('Unexpected support template');
  }
  const maskPattern = /def mask : Fin 6 → Nat := !\[[\s\S]*?\]\n\n/;
  if (!maskPattern.test(templates.support)) throw new Error('Missing support mask declaration');
  const support = templates.support.replaceAll('CoreTwentyNine', stem)
    .replace(/\b208\b/g, String(profiles.length))
    .replace(maskPattern, 'def mask : Fin 6 → Nat := ' + vector(census.support.map(table => table.mask)) + '\n\n');
  files.push({name: stem + 'Support.lean', body: support});
  files.push({name: stem + 'CatalogueFrames.lean',
    body: templates.frames.replaceAll('CoreTwentyNine', stem)});
  files.push({name: stem + 'CataloguePhysical.lean',
    body: templates.physical.replaceAll('CoreTwentyNine', stem)});
  const supported = `import ${stem}ObserverEntries
import ${stem}Support

namespace ${namespace}SupportedObserver

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open ${entryNamespace}

theorem excludes (board : Finset Plane) (spokes : Fin 6 → Fin 7)
    (supported : ∀ omitted, (${namespace}Support.table omitted).Valid spokes) :
    ¬ Contains board (joined spokes) := by
  intro actual
  obtain ⟨entry, equal⟩ := ${namespace}Support.covers_supported spokes supported
  apply entries_excluded board entry
  obtain ⟨p, x, injective, distinct, inside, measured⟩ := actual
  refine ⟨p, x, injective, distinct, inside, ?_⟩
  intro i j ordered
  rw [entry_agrees entry i j ordered]
  simpa only [equal] using measured i j ordered

end ${namespace}SupportedObserver

#print axioms ${namespace}SupportedObserver.excludes
`;
  files.push({name: stem + 'SupportedObserver.lean', body: supported});
  const observer = `import ${stem}CataloguePhysical
import ${stem}SupportedObserver
import PhysicalOnePointExtension

namespace ${namespace}CatalogueObserver

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical ${entryNamespace}
open scoped Classical

theorem excludes (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (spokes : Fin 6 → Fin 7) :
    ¬ Contains board (joined spokes) := by
  intro actual
  have support := ${stem}CataloguePhysical.supported ambient covered spokes
    (monotone subset actual)
  exact ${stem}SupportedObserver.excludes board spokes support actual

def sixCore : Erdos132.PatternRestriction.Colouring 6 6 :=
  Erdos132.ReflectedPattern.colour ${packWord(census.core.word)}

private theorem extension_agrees (spokes : Fin 6 → Fin 7) :
    ∀ i j : Fin 7, i < j →
      PhysicalOnePointExtension.joined (by decide : 0 < 7) (by decide : 6 ≤ 7)
        sixCore spokes i j = joined spokes i j := by
  intro i j ordered
  fin_cases i <;> fin_cases j <;>
    first | omega | rfl

theorem excludes_core (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (large : 7 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ¬ Contains board sixCore := by
  intro actual
  obtain ⟨spokes, extended⟩ := PhysicalOnePointExtension.exists_extension
    (by decide : 0 < 7) (by decide : 6 ≤ 7) board sixCore (by omega) few actual
  apply excludes ambient board subset covered spokes
  obtain ⟨p, x, distinct_sites, distinct_values, inside, measured⟩ := extended
  refine ⟨p, x, distinct_sites, distinct_values, inside, ?_⟩
  intro i j ordered
  rw [← extension_agrees spokes i j ordered]
  exact measured i j ordered

end ${namespace}CatalogueObserver

#print axioms ${namespace}CatalogueObserver.excludes
#print axioms ${namespace}CatalogueObserver.excludes_core
`;
  files.push({name: stem + 'CatalogueObserver.lean', body: observer});
  const manifest = {
    schema: 1, coreId: id, coreWord: census.core.word,
    profiles: profiles.length, canonicalTargets: targets.length,
    cubicCertificates: cubic.length, higherCertificates: higher.length,
    exactDirectedSymmetryEdges: directedEdgesChecked,
    gramPages: pages, nativeLean: 'pending',
    cataloguePremise: 'SixCataloguePhysical.CoversAmbient on the chosen ambient board',
    directCoreConclusion: 'Any subboard with at least seven sites and at most seven distances excludes this six-site core under the catalogue premise.',
    files: files.map(file => ({name: file.name, characters: file.body.length}))
  };
  return {files, manifest};
}

module.exports = { emit };
