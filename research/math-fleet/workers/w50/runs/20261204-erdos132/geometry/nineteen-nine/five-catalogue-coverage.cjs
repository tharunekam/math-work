'use strict';

function build(catalogue, certificates) {
  const pairs = [];
  for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) pairs.push([i, j]);
  function permutations(n) {
    if (n === 0) return [[]];
    return permutations(n - 1).flatMap(row => Array.from({length: n}, (_, i) =>
      [...row.slice(0, i), n - 1, ...row.slice(i)]));
  }
  const orders = permutations(5);
  const targets = catalogue.patterns.map((word, index) => ({kind: 'kept', index, word}))
    .concat(certificates.slice(1).map((record, index) => ({
      kind: 'excluded', index: index + 1, word: Array.from(record.word, Number)})));
  function matrix(word) {
    const result = Array.from({length: 5}, () => Array(5).fill(0));
    pairs.forEach(([i, j], index) => result[i][j] = result[j][i] = Number(word[index]));
    return result;
  }
  const dictionary = new Map();
  for (let target = 0; target < targets.length; target++) {
    const old = matrix(targets[target].word);
    for (const permutation of orders) {
      const raw = pairs.map(([i, j]) => old[permutation[i]][permutation[j]]);
      const names = new Map();
      const normalized = raw.map(color => {
        if (!names.has(color)) names.set(color, names.size);
        return names.get(color);
      }).join('');
      if (dictionary.has(normalized)) continue;
      const colors = Array.from({length: 6}, (_, color) => names.has(color) ? names.get(color) : -1);
      const remaining = Array.from({length: 6}, (_, color) => color).filter(color => !colors.includes(color));
      for (let color = 0; color < 6; color++) if (colors[color] < 0) colors[color] = remaining.shift();
      dictionary.set(normalized, {target,
        sites: permutation.map((_, i) => permutation.indexOf(i)), colors});
    }
  }
  const words = [];
  function enumerate(prefix, maximum) {
    if (prefix.length === 10) {
      words.push(prefix.join(''));
      return;
    }
    for (let color = 0; color <= Math.min(5, maximum + 1); color++) {
      enumerate(prefix.concat(color), Math.max(maximum, color));
    }
  }
  enumerate([], -1);
  const completionCache = new Map();
  function completions(remaining, used) {
    if (remaining === 0) return 1;
    const key = remaining + ',' + used;
    if (!completionCache.has(key)) {
      completionCache.set(key, used * completions(remaining - 1, used) +
        (used < 6 ? completions(remaining - 1, used + 1) : 0));
    }
    return completionCache.get(key);
  }
  function rank(word) {
    let used = 0, result = 0;
    for (let i = 0; i < word.length; i++) {
      const color = Number(word[i]);
      result += color * completions(word.length - i - 1, used);
      used = Math.max(used, color + 1);
    }
    return result;
  }
  const witnesses = [];
  const counts = {normalizedWords: words.length, kept: 0, excludedFive: 0,
    monochromaticFour: 0, directedEdges: 0};
  for (let index = 0; index < words.length; index++) {
    const word = words[index], actual = matrix(word);
    if (rank(word) !== index) throw new Error('Restricted-growth rank mismatch');
    let witness = dictionary.get(word);
    if (!witness) {
      for (let omitted = 0; omitted < 5 && !witness; omitted++) {
        const sites = Array.from({length: 5}, (_, i) => i).filter(i => i !== omitted);
        const lengths = new Set();
        for (let i = 0; i < 4; i++) {
          for (let j = i + 1; j < 4; j++) lengths.add(actual[sites[i]][sites[j]]);
        }
        if (lengths.size === 1) {
          const color = [...lengths][0];
          witness = {target: 2047, sites: sites.concat(omitted),
            colors: [color, ...Array.from({length: 6}, (_, i) => i).filter(i => i !== color)]};
        }
      }
      if (!witness) throw new Error('Uncovered five-site word ' + word);
    }
    if (new Set(witness.sites).size !== 5 || new Set(witness.colors).size !== 6) {
      throw new Error('Noninjective witness');
    }
    if (witness.target === 2047) {
      counts.monochromaticFour++;
      for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) if (i !== j) {
        if (actual[witness.sites[i]][witness.sites[j]] !== witness.colors[0]) {
          throw new Error('Invalid monochromatic witness');
        }
        counts.directedEdges++;
      }
    } else {
      const target = matrix(targets[witness.target].word);
      if (witness.target < catalogue.patterns.length) counts.kept++;
      else counts.excludedFive++;
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) if (i !== j) {
        if (actual[witness.sites[i]][witness.sites[j]] !== witness.colors[target[i][j]]) {
          throw new Error('Invalid catalogue witness');
        }
        counts.directedEdges++;
      }
    }
    let packed = BigInt(witness.target);
    witness.sites.forEach((site, i) => packed |= BigInt(site) << BigInt(11 + 3 * i));
    witness.colors.forEach((color, i) => packed |= BigInt(color) << BigInt(26 + 3 * i));
    if (packed >= 1n << 44n) throw new Error('Witness exceeds 44 bits');
    witnesses.push(packed);
  }
  const blocks = [];
  for (let start = 0; start < witnesses.length; start += 256) {
    let packed = 0n;
    witnesses.slice(start, start + 256).forEach((witness, i) => packed |= witness << BigInt(44 * i));
    blocks.push('0x' + packed.toString(16));
  }
  for (let index = 0; index < witnesses.length; index++) {
    const decoded = (BigInt(blocks[Math.floor(index / 256)]) >> BigInt(44 * (index % 256))) &
      ((1n << 44n) - 1n);
    if (decoded !== witnesses[index]) throw new Error('Packed witness mismatch');
  }
  return {targets, blocks, counts, packing: {recordsPerBlock: 256, recordBits: 44,
    targetBits: 11, siteStart: 11, colorStart: 26, coordinateBits: 3, monochromaticTag: 2047}};
}

function emitDataAndExclusions(coverage, certificates) {
  const packWord = word => word.reduce((value, color, index) =>
    value + (BigInt(color) << BigInt(3 * index)), 0n);
  const words = coverage.targets.map(record => packWord(record.word));
  const blocks = [];
  for (let start = 0; start < words.length; start += 128) {
    let block = 0n;
    words.slice(start, start + 128).forEach((word, index) => block |= word << BigInt(30 * index));
    blocks.push('0x' + block.toString(16));
  }
  const data = `import PatternRestriction
import ReflectedGramSoundness

namespace Erdos132.FiveFullCatalogueData

open Erdos132.PatternRestriction

private def blocks : Fin ${blocks.length} → Nat :=
  ![${blocks.join(',\n    ')}]

def word (index : Fin 1193) : Nat :=
  (blocks ⟨index.val / 128, by have bound := index.isLt; omega⟩ >>>
    (30 * (index.val % 128))) % 1073741824

def model (index : Fin 1193) : Colouring 5 6 :=
  Erdos132.ReflectedPattern.colour (word index)

def kept (index : Fin 922) : Colouring 5 6 :=
  model ⟨index.val, by have bound := index.isLt; omega⟩

def excluded (index : Fin 271) : Colouring 5 6 :=
  model ⟨922 + index.val, by have bound := index.isLt; omega⟩

def edgeLeft : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
def edgeRight : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

def edgeIndex : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8],
    ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

def ofWord (colors : Fin 10 → Fin 6) : Colouring 5 6 :=
  fun i j => colors (edgeIndex i j)

def wordOf (pattern : Colouring 5 6) : Fin 10 → Fin 6 :=
  fun edge => pattern (edgeLeft edge) (edgeRight edge)

theorem label_of_word (pattern : Colouring 5 6) :
    ∀ i j, i ≠ j → label (ofWord (wordOf pattern)) i j = label pattern i j := by
  intro i j distinct
  fin_cases i <;> fin_cases j <;>
    simp_all [label, ofWord, wordOf, edgeIndex, edgeLeft, edgeRight]

def normalizationEmbedding (pattern : Colouring 5 6) (permutation : Equiv.Perm (Fin 6)) :
    Embedding (ofWord (permutation ∘ wordOf pattern)) pattern where
  site := Function.Embedding.refl _
  colour := ⟨permutation.symm, permutation.symm.injective⟩
  edges := by
    intro i j distinct
    change label pattern i j =
      permutation.symm (permutation (label (ofWord (wordOf pattern)) i j))
    rw [permutation.symm_apply_apply, label_of_word pattern i j distinct]

end Erdos132.FiveFullCatalogueData

#print axioms Erdos132.FiveFullCatalogueData.label_of_word
#print axioms Erdos132.FiveFullCatalogueData.normalizationEmbedding
`;
  const excluded = `import FiveFullCatalogueData
import FiveCatalogueGramExclusions

namespace Erdos132.FiveCatalogueObstructions

open Erdos132.PatternRestriction Erdos132.ReflectedPattern
open Erdos132.FiveFullCatalogueData

set_option maxHeartbeats 0
set_option maxRecDepth 150000

theorem excluded_not_realizable : ∀ index : Fin 271, ¬ Realizable (excluded index) := by
  intro index
  fin_cases index
${certificates.slice(1).map((record, index) => `  · let frame : Embedding
        (colour (n := 5) (k := ${record.colors}) 0x${packWord(Array.from(record.word,Number)).toString(16)})
        (excluded ${index}) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : ${record.colors} ≤ 6),
          Fin.castLE_injective (by decide : ${record.colors} ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.${record.name}.no_realization`).join('\n')}

end Erdos132.FiveCatalogueObstructions

#print axioms Erdos132.FiveCatalogueObstructions.excluded_not_realizable
`;
  return [{name:'FiveFullCatalogueData.lean',body:data},
    {name:'FiveCatalogueObstructions.lean',body:excluded}];
}

function emitCoverage(coverage) {
  const variables = ['a','b','c','d','e','f','g','h','i'];
  const vector = entries => '![' + entries.join(', ') + ']';
  const list = entries => '[' + entries.join(', ') + ']';
  function binders(fixed, remaining) {
    const prefix = fixed.slice(), result = [];
    for (const variable of remaining) {
      result.push(`(${variable} : Fin (limit ${list(prefix)}))`);
      prefix.push('asColor ' + variable);
    }
    return {binders:result,entries:prefix};
  }
  const prefixes = [];
  function extend(prefix, maximum) {
    if (prefix.length === 5) { prefixes.push(prefix); return; }
    for (let color = 0; color <= Math.min(5, maximum + 1); color++) {
      extend(prefix.concat(color), Math.max(maximum, color));
    }
  }
  extend([0], 0);
  const privateChecks = prefixes.map(prefix => {
    const shape = binders(prefix.map(String), variables.slice(4));
    return `private theorem checked_${prefix.join('')} :
    ∀ ${shape.binders.join('\n      ')},
      Check (${vector(shape.entries)}) := by decide +kernel`;
  }).join('\n\n');
  const whole = binders(['0'], variables);
  const reconstruction = variables.map((variable, offset) => {
    const index = offset + 1;
    const actualPrefix = Array.from({length:index}, (_,i) => 'word ' + i);
    const typedPrefix = ['0', ...variables.slice(0,offset).map(name => 'asColor ' + name)];
    const equalities = ['limit','first',...variables.slice(0,offset).map(name=>name+'_value')];
    return `  have ${variable}_bound := next_bound word normalized (${index} : Fin 10)
    ${list(actualPrefix)} (by
      intro j earlier
      fin_cases j <;> simp_all)
  let ${variable} : Fin (limit ${list(typedPrefix)}) :=
    ⟨(word ${index}).val, by simpa only [${equalities.join(', ')}] using ${variable}_bound⟩
  have ${variable}_value : asColor ${variable} = word ${index} := by
    apply Fin.ext
    change (word ${index}).val % 6 = (word ${index}).val
    exact Nat.mod_eq_of_lt (word ${index}).isLt`;
  }).join('\n');
  const source = `import FiveFullCatalogueData
import FiniteWordPrefix

namespace Erdos132.FiveCatalogueCoverage

open Erdos132.PatternRestriction Erdos132.ReflectedPattern
open Erdos132.FiveFullCatalogueData Erdos132.FiniteWordPrefix

set_option maxHeartbeats 0
set_option maxRecDepth 150000

private def blocks : Fin ${coverage.blocks.length} → Nat :=
  ![${coverage.blocks.join(',\n    ')}]

def completions : Nat → Nat → Nat
  | 0, _ => 1
  | remaining + 1, used =>
    used * completions remaining used +
      if used < 6 then completions remaining (used + 1) else 0

def rankFrom : List (Fin 6) → Nat → Nat
  | [], _ => 0
  | head :: tail, used =>
    head.val * completions tail.length used + rankFrom tail (max used (head.val + 1))

def rank (word : Fin 10 → Fin 6) : Nat :=
  rankFrom (List.ofFn word) 0

def code (word : Fin 10 → Fin 6) : Nat :=
  (blocks ⟨(rank word / 256) % ${coverage.blocks.length}, Nat.mod_lt _ (by decide)⟩ >>>
    (44 * (rank word % 256))) % 17592186044416

def tag (word : Fin 10 → Fin 6) : Nat := code word % 2048

def modelIndex (word : Fin 10 → Fin 6) : Fin 1193 :=
  ⟨tag word % 1193, Nat.mod_lt _ (by decide)⟩

def site (word : Fin 10 → Fin 6) (index : Fin 5) : Fin 5 :=
  ⟨((code word >>> (11 + 3 * index.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

def color (word : Fin 10 → Fin 6) (index : Fin 6) : Fin 6 :=
  ⟨((code word >>> (26 + 3 * index.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩

def Check (word : Fin 10 → Fin 6) : Prop :=
  Function.Injective (site word) ∧ Function.Injective (color word) ∧
    if tag word = 2047 then
      ∀ i j : Fin 4, i ≠ j →
        label (ofWord word) (site word i.castSucc) (site word j.castSucc) = color word 0
    else
      ∀ i j : Fin 5, i ≠ j →
        label (ofWord word) (site word i) (site word j) =
          color word (label (model (modelIndex word)) i j)

private instance (word : Fin 10 → Fin 6) : Decidable (Check word) := by
  unfold Check
  infer_instance

def limit (prefix : List (Fin 6)) : Nat := min 6 (maximum prefix + 2)

def asColor {n : Nat} (value : Fin n) : Fin 6 :=
  ⟨value.val % 6, Nat.mod_lt _ (by decide)⟩

${privateChecks}

private theorem rgs_checked :
    ∀ ${whole.binders.join('\n      ')},
      Check (${vector(whole.entries)}) := by
  intro ${variables.join(' ')}
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
${prefixes.map(prefix=>'  · exact checked_'+prefix.join('')+' e f g h i').join('\n')}

theorem checked (word : Fin 10 → Fin 6) (normalized : Normalized word) : Check word := by
  have first : word 0 = 0 := Fin.ext (first_zero word normalized)
${reconstruction}
  have result := rgs_checked ${variables.join(' ')}
  have equal : ${vector(whole.entries)} = word := by
    funext j
    fin_cases j
    · exact first.symm
${variables.map(variable=>'    · exact '+variable+'_value').join('\n')}
  simpa only [equal] using result

def regularEmbedding (word : Fin 10 → Fin 6) (checked : Check word)
    (regular : tag word ≠ 2047) :
    Embedding (model (modelIndex word)) (ofWord word) where
  site := ⟨site word, checked.1⟩
  colour := ⟨color word, checked.2.1⟩
  edges := by
    have result := checked.2.2
    rw [if_neg regular] at result
    exact result

def monochromaticEmbedding (word : Fin 10 → Fin 6) (checked : Check word)
    (monochromatic : tag word = 2047) :
    Embedding (colour (n := 4) (k := 1) 0) (ofWord word) where
  site := ⟨fun i => site word i.castSucc, by
    intro i j equal
    have same := checked.1 equal
    apply Fin.ext
    exact congrArg Fin.val same⟩
  colour := ⟨fun _ => color word 0, by
    intro i j _
    exact Subsingleton.elim i j⟩
  edges := by
    have result := checked.2.2
    rw [if_pos monochromatic] at result
    exact result

end Erdos132.FiveCatalogueCoverage

#print axioms Erdos132.FiveCatalogueCoverage.checked
#print axioms Erdos132.FiveCatalogueCoverage.regularEmbedding
#print axioms Erdos132.FiveCatalogueCoverage.monochromaticEmbedding
`;
  return {name:'FiveCatalogueCoverage.lean',body:source,prefixChecks:prefixes.length};
}

function auditSources(files) {
  const source = new Map(files.map(file => [file.name, file.body]));
  function blocks(name) {
    const body = source.get(name);
    const match = body.match(/private def blocks : Fin (\d+) → Nat :=\s*!\[([\s\S]*?)\]/);
    if (!match) throw new Error('Missing packed block declaration in ' + name);
    const values = [...match[2].matchAll(/0x[0-9a-f]+/g)].map(match => BigInt(match[0]));
    if (values.length !== Number(match[1])) throw new Error('Packed block count mismatch');
    return values;
  }
  const targetBlocks = blocks('FiveFullCatalogueData.lean');
  const witnessBlocks = blocks('FiveCatalogueCoverage.lean');
  const targets = Array.from({length:1193},(_,index)=>{
    const value=(targetBlocks[Math.floor(index/128)]>>BigInt(30*(index%128)))&((1n<<30n)-1n);
    return Array.from({length:10},(_,edge)=>Number((value>>BigInt(3*edge))&7n));
  });
  if(targets.some(word=>word.some(color=>color>=6)))throw new Error('Target color exceeds six');
  const pairs=[];
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
  const matrix=word=>{
    const values=Array.from({length:5},()=>Array(5).fill(0));
    pairs.forEach(([i,j],edge)=>values[i][j]=values[j][i]=word[edge]);
    return values;
  };
  const targetMatrices=targets.map(matrix);
  const counts={normalizedWords:0,kept:0,excludedFive:0,monochromaticFour:0,directedEdges:0};
  const targetUses=Array(1193).fill(0);
  const prefixes=new Set();
  const byColors=Array(7).fill(0);
  function inspect(word) {
    const index=counts.normalizedWords++;
    const packed=(witnessBlocks[Math.floor(index/256)]>>BigInt(44*(index%256)))&((1n<<44n)-1n);
    const target=Number(packed&2047n);
    const sites=Array.from({length:5},(_,i)=>Number((packed>>BigInt(11+3*i))&7n)%5);
    const colors=Array.from({length:6},(_,i)=>Number((packed>>BigInt(26+3*i))&7n)%6);
    if(new Set(sites).size!==5||new Set(colors).size!==6)throw new Error('Witness injection failed at '+index);
    const actual=matrix(word);
    prefixes.add(word.slice(0,5).join(''));
    byColors[Math.max(...word)+1]++;
    if(target===2047) {
      counts.monochromaticFour++;
      for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j) {
        if(actual[sites[i]][sites[j]]!==colors[0])throw new Error('Four-site edge failed at '+index);
        counts.directedEdges++;
      }
    } else {
      if(target>=1193)throw new Error('Unexpected model index');
      targetUses[target]++;
      if(target<922)counts.kept++;else counts.excludedFive++;
      const model=targetMatrices[target];
      for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j) {
        if(actual[sites[i]][sites[j]]!==colors[model[i][j]])throw new Error('Model edge failed at '+index);
        counts.directedEdges++;
      }
    }
  }
  const prefix=[];
  function visit() {
    if(prefix.length===10){inspect(prefix);return;}
    const bound=Math.min(6,2+(prefix.length?Math.max(...prefix):-1));
    for(let color=0;color<bound;color++){prefix.push(color);visit();prefix.pop();}
  }
  visit();
  const checker=source.get('FiveCatalogueCoverage.lean');
  const declared=[...checker.matchAll(/private theorem checked_(\d{5})\s*:/g)].map(match=>match[1]);
  const dispatched=[...checker.matchAll(/exact checked_(\d{5}) e f g h i/g)].map(match=>match[1]);
  const expected=[...prefixes].sort();
  if(JSON.stringify(declared)!==JSON.stringify(expected)||JSON.stringify(dispatched)!==JSON.stringify(expected)) {
    throw new Error('Prefix dispatch differs from the complete enumeration');
  }
  const obstructions=source.get('FiveCatalogueObstructions.lean');
  const references=[...obstructions.matchAll(/FiveCatalogueGram\.Pattern(\d{3})\.no_realization/g)].map(match=>Number(match[1]));
  if(references.length!==271||references.some((value,index)=>value!==index+1))throw new Error('Obstruction dispatch mismatch');
  return {schema:1,...counts,normalizedByUsedColors:byColors.slice(1),
    targetModels:targets.length,usedTargetModels:targetUses.filter(count=>count>0).length,
    prefixChecks:declared.length,obstructionDispatches:references.length,nativeLean:'pending'};
}

module.exports = { build, emitDataAndExclusions, emitCoverage, auditSources };
