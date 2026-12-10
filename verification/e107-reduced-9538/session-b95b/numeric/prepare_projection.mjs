/** Source-bound numerical diagnostic; this does not certify the registered H2. */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { resolve, dirname } from 'node:path';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { encode16 } from '../baseline/archive_base64/formula.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const originalPath = resolve(here, '../../one-split/sess-20261209-0333-bdd2/registered/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean');
const candidatePath = resolve(process.argv[2] ?? resolve(here, '../optimizer/trie_candidate.lean'));
const output = resolve(process.argv[3] ?? resolve(here, 'projection'));
const sha = text => createHash('sha256').update(text).digest('hex');
const original = readFileSync(originalPath, 'utf8');
const candidate = readFileSync(candidatePath, 'utf8');
if (sha(original) !== '26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb') throw Error('unbound original');
const maskOf = text => text.match(/def selectedMask : Nat := (0x[0-9a-f]+)/)[1];
if (maskOf(original) !== maskOf(candidate)) throw Error('changed selected mask');
const mask = BigInt(maskOf(original));
const generated = encode16().clauses;
const selected = generated.filter((_, i) => !!(mask >> BigInt(i) & 1n))
  .map(row => row.map(l => 2 * Math.abs(l) + Number(l < 0)));
if (generated.length !== 26849 || selected.length !== 9538) throw Error('unexpected clause count');
const block = (text, name) => {
  const start = text.indexOf(`namespace ${name}\n`);
  if (start < 0) throw Error(`missing namespace ${name}`);
  const marker = `end ${name}`;
  const end = text.indexOf(marker, start);
  if (end < 0) throw Error(`missing end ${name}`);
  return text.slice(start, end + marker.length);
};
const lazy = candidate.includes('namespace E107Optimized.LazyResolution\n');
const packed = candidate.includes('namespace E107PackedRawB95b\n');
const readerBase = candidate.includes('private def packedClause');
const checkerName = lazy ? 'E107Optimized.LazyResolution' : 'E107Optimized.Resolution';
const core = 'import Init\n\n' + ['Fleet107', 'E107Optimized', 'OMA.E107TraceSolver', checkerName,
  ...(packed ? ['E107PackedRawB95b'] : [])]
  .map(name => block(candidate, name)).join('\n\n') + '\n';
const ar = row => '#[' + row.join(',') + ']';
let rows = 'import NumericCore\n\nnamespace NumericRows\n';
const names = [];
for (let i = 0; !packed && i < selected.length; i += 100) {
  const name = `rows${i}`;
  rows += `private def ${name} : Array (Array Nat) := ${ar(selected.slice(i, i + 100).map(ar))}\n`;
  names.push(name);
}
rows += packed ? 'def raw : Array (Array Nat) := E107PackedRawB95b.raw\n' :
  `def raw : Array (Array Nat) := ${names.join(' ++ ')}\n`;
const encoderStart = candidate.indexOf('private def maskClause (c : RawClause)');
const encoderEnd = candidate.indexOf('private def explain (s : Machine)', encoderStart);
if (encoderStart < 0 || encoderEnd < 0) throw Error('missing raw encoder');
rows += candidate.slice(encoderStart, encoderEnd)
  .replace('private def maskClause (c : RawClause) : Clause', 'def maskClause (c : Array Nat) : Fleet107.Clause')
  .replaceAll('(varId l)', '(l / 2)');
rows += 'def base : Array Fleet107.Clause := raw.map maskClause\n';
rows += readerBase ? 'def tree := E107Optimized.LazyResolution.ofReader 9538 (fun i => maskClause (E107PackedRawB95b.rawRow i))\n' :
  lazy ? 'def tree := E107Optimized.LazyResolution.ofArray base\n' :
  'def tree := E107Optimized.PArray.ofArray base\n';
rows += 'end NumericRows\n';

const words = candidate.match(/private def validWords : Array Nat := #\[[^\]]*\]/)[0];
if (words !== original.match(/private def validWords : Array Nat := #\[[^\]]*\]/)[0]) throw Error('changed 990 words');
const unitStart = candidate.indexOf('private def unitsAt');
const unitEnd = candidate.indexOf('private def declared', unitStart);
const units = candidate.slice(unitStart, unitEnd);
if (units !== original.slice(original.indexOf('private def unitsAt'), original.indexOf('private def declared'))) throw Error('changed units');
const choices = block(candidate, 'OMA.E107ReachChoices');
if (choices !== block(original, 'OMA.E107ReachChoices')) throw Error('changed reconstruction choices');
const compute = candidate.slice(candidate.indexOf('private def compactChainData :'), candidate.indexOf('theorem target_from_checks (allCases'));
if (!compute.includes('private def complete (i : Fin 990)')) throw Error('missing exact cases');
const numeric = 'import NumericRows\n\n' + choices + '\n\nnamespace ExactTrieNumeric\nopen OMA.E107TraceSolver Fleet107\n' + words + '\n' + units +
  '\nprivate abbrev selectedRaw := NumericRows.raw\nprivate abbrev selectedBase := NumericRows.base\nprivate abbrev selectedTree := NumericRows.tree\n' + compute +
  '\ndef success (i : Fin 990) : Bool := decide (complete i)\n' +
  'def traceLength (i : Fin 990) : Nat := (hybridTrace i).length\n' +
  'def usesSplit (i : Fin 990) : Bool := (splitHints i.val).isSome\n' +
  'end ExactTrieNumeric\n';
const replay = 'import TrieNumeric\n\ndef main (args : List String) : IO UInt32 := do\n' +
  '  let start := (args[0]?.getD "0").toNat!\n  let stop := (args[1]?.getD "990").toNat!\n' +
  '  if start ≥ stop || stop > 990 then throw <| IO.userError "expected 0 ≤ start < end ≤ 990"\n' +
  '  let output ← IO.getStdout\n  let began ← IO.monoMsNow\n  for i in [start:stop] do\n' +
  '    let before ← IO.monoMsNow\n    if h : i < 990 then\n' +
  '      unless ExactTrieNumeric.success ⟨i,h⟩ do throw <| IO.userError s!"case {i} failed"\n' +
  '    else throw <| IO.userError "invalid case number"\n' +
  '    let after ← IO.monoMsNow\n    output.putStrLn s!"case {i}: passed in {after-before} ms"\n    output.flush\n' +
  '  let ended ← IO.monoMsNow\n  output.putStrLn s!"verified [{start}, {stop}) in {ended-began} ms"\n  return 0\n';
mkdirSync(output, { recursive: true });
const files = { 'NumericCore.lean': core, 'NumericRows.lean': rows, 'TrieNumeric.lean': numeric, 'NativeReplay.lean': replay };
for (const [name, text] of Object.entries(files)) writeFileSync(resolve(output, name), text);
const manifest = {
  session: 'sess-20261210-0027-b95b', purpose: 'Numerical performance diagnostic; not an official proof receipt.',
  original_sha256: sha(original), candidate_sha256: sha(candidate),
  raw_generated_rows: generated.length, selected_rows: selected.length, checker: checkerName,
  packed_input: packed, read_on_demand_base: readerBase,
  selected_json_sha256: sha(JSON.stringify(selected)),
  source_binding: 'Exact 990 words, units, choice stream, selected mask, numerical definitions, and optimized checker copied from the bound candidate. Raw rows regenerated with the archived independent encode16 formula.',
  files: Object.fromEntries(Object.entries(files).map(([name, text]) => [name, {bytes: Buffer.byteLength(text), sha256: sha(text)}])),
};
writeFileSync(resolve(output, 'manifest.json'), JSON.stringify(manifest, null, 2) + '\n');
console.log(JSON.stringify(manifest, null, 2));
