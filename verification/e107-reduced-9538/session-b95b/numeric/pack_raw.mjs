/** Pack the untrusted reconstruction input. Sound replay still uses its proved base. */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { encode16 } from '../baseline/archive_base64/formula.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const readerBase = args.includes('--reader-base');
const positional = args.filter(s => !s.startsWith('--'));
const candidatePath = resolve(positional[0] ?? resolve(here, '../optimizer/trie_candidate.lean'));
const output = resolve(positional[1] ?? resolve(here, 'packed'));
const text = readFileSync(candidatePath, 'utf8');
const sha = s => createHash('sha256').update(s).digest('hex');
const mask = BigInt(text.match(/def selectedMask : Nat := (0x[0-9a-f]+)/)[1]);
const rows = encode16().clauses.filter((_, i) => !!(mask >> BigInt(i) & 1n))
  .map(row => row.map(l => 2 * Math.abs(l) + Number(l < 0)));
if (rows.length !== 9538) throw Error('unexpected row count');
let packed = 0n;
for (let i = rows.length - 1; i >= 0; --i) {
  const row = rows[i];
  if (row.length < 1 || row.length > 3 || row.some(l => l >= 4096)) throw Error('row does not fit');
  let word = BigInt(row.length);
  row.forEach((l, j) => { word |= BigInt(l) << BigInt(2 + 12*j); });
  packed = (packed << 38n) | word;
}
for (let i = 0; i < rows.length; ++i) {
  const word = (packed >> BigInt(38*i)) & ((1n << 38n) - 1n);
  const unpacked = Array.from({length: Number(word & 3n)}, (_, j) => Number((word >> BigInt(2+12*j)) & 4095n));
  if (JSON.stringify(unpacked) !== JSON.stringify(rows[i])) throw Error(`round trip failed at ${i}`);
}
const body = `namespace E107PackedRawB95b

/- This literal is untrusted certificate reconstruction data. Any generated
trace must still pass the sound resolution checker against the semantic base. -/
private def packed : Nat := 0x${packed.toString(16)}

def rawRow (i : Nat) : Array Nat :=
  if i < 9538 then
    let word := (packed >>> (38 * i)) &&& 274877906943
    let a := (word >>> 2) &&& 4095
    let b := (word >>> 14) &&& 4095
    let c := (word >>> 26) &&& 4095
    match word % 4 with
    | 1 => #[a]
    | 2 => #[a,b]
    | 3 => #[a,b,c]
    | _ => #[]
  else #[]

def raw : Array (Array Nat) := Array.ofFn (fun i : Fin 9538 => rawRow i.val)

end E107PackedRawB95b
`;
const marker = 'private def selectedRaw := E107VerifiedSelection.select selectedMask raw';
if (text.split(marker).length !== 2) throw Error('missing exact replacement marker');
let rendered = text.replace('namespace OMA.E107CompactProof\n', body + '\nnamespace OMA.E107CompactProof\n')
  .replace(marker, 'private def selectedRaw := E107PackedRawB95b.raw');
if (readerBase) {
  const treeMarker = 'private def selectedTree := E107Optimized.LazyResolution.ofArray selectedBase\n';
  if (rendered.split(treeMarker).length !== 2) throw Error('expected lazy checker candidate');
  const encoderStart = text.indexOf('private def maskClause (c : RawClause)');
  const encoderEnd = text.indexOf('private def explain (s : Machine)', encoderStart);
  const encoder = text.slice(encoderStart, encoderEnd)
    .replace('private def maskClause (c : RawClause) : Clause :=',
      'private def packedClause (i : Nat) : Clause :=\n  let c := E107PackedRawB95b.rawRow i')
    .replaceAll('(varId l)', '(l / 2)');
  if (!encoder.includes('let c :=')) throw Error('failed encoder extraction');
  const equality = 'set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n' +
    'private theorem packedRows_eq : (List.range 9538).map packedClause = selectedBase.toList := by\n  decide +kernel\n\n' +
    'private def selectedTree := E107Optimized.LazyResolution.ofReader 9538 packedClause\n';
  rendered = rendered.replace(treeMarker, encoder + equality);
  const bridge = '  apply E107Optimized.LazyResolution.valid_of_array_case\n';
  if (rendered.split(bridge).length !== 2) throw Error('missing semantic bridge');
  rendered = rendered.replace(bridge, '  apply E107Optimized.LazyResolution.valid_of_reader_case (eq := packedRows_eq)\n');
}
if (Buffer.byteLength(rendered) > 524288) throw Error(`candidate exceeds source limit: ${Buffer.byteLength(rendered)}`);
mkdirSync(output, {recursive: true});
writeFileSync(resolve(output, 'PackedRows.lean'), 'import Init\n\n'+body);
writeFileSync(resolve(output, 'packed_candidate.lean'), rendered);
const manifest = {
  session: 'sess-20261210-0027-b95b', status: 'UNVERIFIED_CANDIDATE', reader_base: readerBase,
  input_sha256: sha(text), packed_module_sha256: sha('import Init\n\n'+body),
  candidate_sha256: sha(rendered), candidate_bytes: Buffer.byteLength(rendered),
  rows: rows.length, literals: rows.reduce((s, r) => s+r.length, 0), word_bits: 38,
  exact_round_trips: rows.length, raw_json_sha256: sha(JSON.stringify(rows)),
  proof_obligation: readerBase ?
    'The full proof requires a one-time kernel-checked equality of all packed clauses to the original selectedBase and all 990 checked traces. No equality or full proof is assumed by this generator.' :
    'This change replaces only the input to the untrusted reconstructor. It provides no accepted registered proof. Every emitted trace remains subject to the existing sound checker against selectedBase.',
};
writeFileSync(resolve(output, 'manifest.json'), JSON.stringify(manifest,null,2)+'\n');
console.log(JSON.stringify(manifest,null,2));
