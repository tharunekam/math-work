import fs from 'node:fs';
import {createHash} from 'node:crypto';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const sha=t=>createHash('sha256').update(t).digest('hex');
const generate=function(s){const single=(str,from,to)=>{if(str.split(from).length!==2)throw Error('expected a single occurrence of '+from.slice(0,68));return str.replace(from,to)};
const left=s.indexOf('namespace W402.BlockNumbers\n'),right=s.indexOf('end W402.BlockNumbers',left)+'end W402.BlockNumbers'.length;
if(left<0||right<=left)throw Error('missing registered concrete array');
const definition=`namespace W402.BlockData

structure Certificate where
  data : Bytes
  count : Nat
  initialIndex : Fin count
  covered : Covered (test data) 0 count
  root_eq : root data initialIndex.val = W402.ConcreteMemo.initialBoard

end W402.BlockData`;
let out=s.slice(0,left)+definition+s.slice(right);
out=single(out,`private theorem last_block_root : W402.BlockData.root W402.BlockNumbers.current 1062 = initialBoard := by
  rfl

`, '');
out=single(out,'theorem bounded_unrealizable {V : Type*}', 'theorem bounded_unrealizable (certificate : W402.BlockData.Certificate) {V : Type*}');
out=single(out,`  have closed := W402.BlockData.bounded_root world apart W402.BlockNumbers.current 1063
    W402.BlockNumbers.all_checked ⟨1062, by decide⟩
  simpa only [last_block_root] using closed`,`  have closed := W402.BlockData.bounded_root world apart certificate.data certificate.count
    certificate.covered certificate.initialIndex
  simpa only [certificate.root_eq] using closed`);
out=single(out,'theorem bounded_two_defects :','theorem bounded_two_defects (certificate : W402.BlockData.Certificate) :');
out=single(out,'exact bounded_unrealizable world','exact bounded_unrealizable certificate world');
out=single(out,'theorem OMA.solution : OMA.','theorem W402.certificate_implies_registered (certificate : W402.BlockData.Certificate) : OMA.');
out=single(out,' := W402.ConcreteMemo.bounded_two_defects\n',' := W402.ConcreteMemo.bounded_two_defects certificate\n');
return out+'\n#print axioms W402.GrowthProgram.Placement.eitherCopy\n#print axioms W402.BlockData.bounded_root\n#print axioms W402.certificate_implies_registered\n';};
const main=read('../candidate.lean'),expected=JSON.parse(read('./source-map.json'));
if(sha(main)!==expected.exact_theorem_sha256)throw Error('unexpected single-file theorem');
const source=generate(main);
if(source!==read('./GraphCertificate.lean')||sha(source)!==expected.semantic_sha256||Buffer.byteLength(source)!==expected.semantic_bytes)throw Error('graph certificate source mismatch');
if(/\\b(?:sorry|admit|axiom)\\b/.test(source)||source.includes('theorem OMA.solution'))throw Error('not an audited research-only implication');
console.log(JSON.stringify(expected));
