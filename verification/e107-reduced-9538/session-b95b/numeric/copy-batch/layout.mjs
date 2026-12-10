// Byte accounting only. No files are submitted or registered.
// node layout.mjs path/to/parents.json path/to/hosted/proof.lean
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {strict as assert} from 'node:assert';
import {packLZ} from './lz.mjs';
const hash=s=>createHash('sha256').update(s).digest('hex');
const bytes=s=>Buffer.byteLength(s,'utf8');
const rows=JSON.parse(readFileSync(process.argv[2],'utf8'));
const s=readFileSync(process.argv[3],'utf8');
const core=readFileSync(new URL('CopyCore.lean',import.meta.url),'utf8');
const report=JSON.parse(readFileSync(new URL('packing.json',import.meta.url),'utf8'));
assert.equal(hash(s),'42c34f6356c0989b77ba87806115912d0e6a72b42f1d64dd9ede702c7d32395c');
assert.equal(hash(core),'42ac1ea3c281e5f11f7908eeedadd93c7af24545f3fdfcd138b00e2850961760');
assert.equal(rows.length,990);
function span(from,to,source=s) {
  const i=source.indexOf(from),j=source.indexOf(to,i);
  assert(i>=0&&j>i,from);
  return source.slice(i,j);
}
const prefix=s.slice(0,s.indexOf('private def selectedRaw :='))
  .replace(span('namespace OMA.E107ReachChoices','end OMA.E107ReachChoices')+'end OMA.E107ReachChoices','')
  .replace(span('private abbrev RawClause','def caseDB (base'),
    'private abbrev RawClause := Array Nat\nprivate def varId (l : Nat) := l / 2\n'+span('private def maskClause (c : RawClause)','private def explain'))
  .replace(span('def caseResult (base','def code (i : Nat)'),'');
const decoder='namespace Copy91\n'+span('private structure Reader where','private def validWords',core)+'end Copy91\n';
const sourcePrelude=prefix+'\n'+decoder+'\nprivate def localPacket : Nat → List String\n';
const lines=rows.map((r,i)=>{
  assert.equal(r.index,i);
  return '  | '+i+' => '+JSON.stringify(packLZ(r.parents).match(/.{1,32}/g))+'\n';
});
function suffix(lo,n) {
  return `  | _ => []

private def okAt (i : Nat) : Bool :=
  E107Optimized.LazyResolution.traceChecks
    (E107Optimized.LazyResolution.caseDB selectedTree (unitsAt i))
    (Copy91.decode (localPacket i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem localCheck : ∀ j : Fin ${n}, okAt (${lo} + j.val) = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem localRefutation (j : Fin ${n}) (v : Nat → Bool) :
    ¬ Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase (unitsAt (${lo} + j.val))) := by
  intro h
  have good : E107Optimized.LazyResolution.Valid v
      (E107Optimized.LazyResolution.caseDB selectedTree (unitsAt (${lo} + j.val))) :=
    E107Optimized.LazyResolution.valid_of_reader_case h packedRows_eq
  exact (E107Optimized.LazyResolution.traceChecks_sound _ _ (localCheck j)) good

end OMA.E107CompactProof
`;
}
let next=0;
const ranges=report.branches_32_byte_strings.optimal_ranges.map(([lo,hi,weight])=>{
  assert.equal(lo,next);next=hi;
  const cases=lines.slice(lo,hi).join('');
  assert.equal(bytes(cases),weight);
  const src=sourcePrelude+cases+suffix(lo,hi-lo);
  return {lo,hi,bytes:bytes(src),spare:524288-bytes(src),sha256:hash(src)};
});
assert.equal(next,990);assert.equal(ranges.length,32);
console.log(JSON.stringify({scope:'Actual UTF-8 size of generated research modules; not compiled, linted, registered or submitted. Excludes any eventual registration, semantic bridge to the parent, or OMA.solution wrapper. An import and many shared declarations remain in each measurement.',
revised_stock_sha256:hash(s),copy_core_sha256:hash(core),prefix_bytes:bytes(prefix),decoder_bytes:bytes(decoder),max_bytes:Math.max(...ranges.map(r=>r.bytes)),min_spare:Math.min(...ranges.map(r=>r.spare)),ranges},null,2));
