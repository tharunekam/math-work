#!/usr/bin/env node
// sess-20261211-2304-n2xr: derive V6 only; all V5 inputs remain immutable.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
const here=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(here,name),'utf8');
const write=(name,s)=>fs.writeFileSync(path.join(here,name),s);
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const json=s=>JSON.parse(s);
const dump=x=>JSON.stringify(x,null,2)+'\n';
const baseSource=read('ParentCandidateV5.lean');
const basePacked=read('packed-flat-manifest.json');
const reserveText=read('reserve-lz-v5/threshold-reserve.json');
const reserve=json(reserveText);
if(sha(baseSource)!==reserve.base_candidate_sha256||sha(basePacked)!==reserve.base_packed_manifest_sha256)throw Error('V5 reserve pin mismatch');
const packed=json(basePacked);
for(const change of reserve.entries){
 const e=packed.entries[change.base_entry_index];
 if(sha(e.original)!==change.original_sha256||e.used!==change.old_used)throw Error('Reserve identity mismatch');
 const m=/^Jr 0 \[([0-9a-fx,]+)\]$/.exec(change.new_expression);
 if(!m)throw Error('Invalid reserved expression');
 const words=m[1].split(',');
 if(words.length%2!==0)throw Error('Odd reserve length');
 const ops=[];
 for(let i=0;i<words.length;i+=2){
  const tag=Number(words[i]);
  if(!Number.isSafeInteger(tag)||tag<0)throw Error('Invalid tag');
  if(tag===0){if(!/^0x[0-9a-f]+$/.test(words[i+1]))throw Error('Invalid literal');ops.push({tag,value:words[i+1].slice(2),kind:'marked_literal'});}
  else{const value=Number(words[i+1]);if(!Number.isSafeInteger(value)||value<tag)throw Error('Invalid copy');ops.push({tag,value,kind:'copy'});}
 }
 if(ops.length!==change.operation_count)throw Error('Reserve operation mismatch');
 e.ops=ops;e.expr=change.new_expression;e.used=change.new_used;
}
packed.integration={session_id:reserve.session_id,base_manifest_sha256:sha(basePacked),reserve_manifest_sha256:sha(reserveText),reserve_equalities_sha256:reserve.equality_source_sha256,changed_identity_count:reserve.changed_identity_count,decoder_unchanged:true,status:'Applied to V6 only after concrete V5 checker failures; full parent remains unverified.'};
const packedV6=dump(packed);write('packed-flat-v6-manifest.json',packedV6);
const manifest=json(read('transformation-v5-manifest.json'));
manifest.status='V6 addresses concrete V5 stock-run 48902593106 diagnostics. Full parent UNVERIFIED until exact stock checker succeeds.';
manifest.predecessor={candidate:'ParentCandidateV5.lean',sha256:sha(baseSource),bytes:Buffer.byteLength(baseSource),stock_run:48902593106,stock_result:'FAILED_COMPILATION'};
manifest.whitespace_policy+=' Preserve every original gap after <, >, ≤ or ≥ before an identifier, preventing dynamically registered Mathlib InitialSeg/PrincipalSeg notation from consuming a comparison.';
manifest.packed_manifest={file:'packed-flat-v6-manifest.json',sha256:sha(packedV6),base_sha256:sha(basePacked),reserve_sha256:sha(reserveText),encoded_literal_count:packed.entries.filter(e=>e.used).length,changed_identity_count:reserve.changed_identity_count,reserve_equalities_sha256:reserve.equality_source_sha256};
manifest.counted_proof_term_repairs={H2:[
 {before:'rw [Table.full, popLe3_eq_min hlt]',after:'rw [Table.full, popLe3, popLe3_eq_min hlt]',count:2,reason:'Unfold H2 abbreviation before matching the shared H1 theorem.'},
 {before:'rw [Table.full,popLe3_eq_min lt]',after:'rw [Table.full,popLe3,popLe3_eq_min lt]',count:2,reason:'Unfold H2 abbreviation before matching the shared H1 theorem.'},
 {before:'rw [shortage,popLe3_eq_min (upper_lt q s x),decide_eq_true_eq] at bad',after:'rw [shortage,popLe3,popLe3_eq_min (upper_lt q s x),decide_eq_true_eq] at bad',count:1,reason:'Unfold H2 abbreviation in the hypothesis before matching the shared H1 theorem.'}
],Reducer:[
 {before:'      apply alternating_copy G (n := 2) (by decide) ![a,b] ![u,v]\n      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind\n      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind',after:'      apply alternating_copy G (n := 2) (by decide) ![a,b] ![u,v]\n      · intro j k; fin_cases j <;> fin_cases k <;> (simp_all; grind)\n      · intro j k; fin_cases j <;> fin_cases k <;> (simp_all; grind)',count:1,reason:'Exact two stock linter.unnecessarySeqFocus warnings; no linter disabled.'},
 {before:'  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩',after:'  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩',count:1,reason:'Exact stock style.haveILetI warning in proposition proof; no linter disabled.'}
]};
manifest.generator_repairs.dynamic_comparison_notation='V5 removed comparison gaps and formed Mathlib tokens ≤i and ≤s, causing the earliest finite-search parser errors, zL Prop/Type cascades and tail parse errors. V6 preserves original gaps after ≤/≥ before identifiers.';
manifest.generator_repairs.popLe3_unfold='Five H2 rw lists now explicitly unfold the H2 popLe3 abbreviation before applying the aliased H1 popLe3_eq_min theorem. Original patterns have verified multiplicities 2/2/1.';
manifest.generator_repairs.numeric_representations='49 alternative bit-level encodings from the previously separate kernel-proved reserve save 633 bytes. The decoder and every original natural number remain unchanged; 100 of 113 original large literals are encoded in V6.';
manifest.generator_repairs.reported_style='Two exact unnecessarySeqFocus and one exact haveILetI warnings repaired without changing linter settings.';
manifest.candidate_stats={status:'Awaiting deterministic V6 construction'};
write('transformation-v6-manifest.json',dump(manifest));
let script=read('compact-parent-v5.mjs');
function replaceOnce(a,b){if(script.split(a).length!==2)throw Error('Builder replacement not unique: '+a);script=script.replace(a,b);}
replaceOnce('Usage: node compact-parent.mjs','Usage: node compact-parent-v6.mjs');
replaceOnce("'ParentCandidateV5.lean'","'ParentCandidateV6.lean'");
replaceOnce("'transformation-v5-manifest.json'","'transformation-v6-manifest.json'");
replaceOnce("const packed=JSON.parse(fs.readFileSync(path.join(here,'packed-flat-manifest.json'),'utf8'));","const packedText=fs.readFileSync(path.join(here,'packed-flat-v6-manifest.json'),'utf8');\nconst packed=JSON.parse(packedText);");
replaceOnce("const E=(()=>{","if(sha256(packedText)!==manifest.packed_manifest.sha256)throw Error('Packed V6 pin mismatch');\nconst E=(()=>{");
replaceOnce('["<",">"].includes(prev.text)','["<",">","≤","≥"].includes(prev.text)');
replaceOnce("const names={...manifest.own_declaration_and_namespace_map,...manifest.local_h_binder_map};","function countedRepairs(part,source){\n for(const r of manifest.counted_proof_term_repairs[part]??[]){\n  if(source.split(r.before).length-1!==r.count)throw Error('Counted repair multiplicity mismatch: '+part+' '+r.before);\n  source=source.split(r.before).join(r.after);\n }\n return source;\n}\nh2=countedRepairs('H2',h2);reducer=countedRepairs('Reducer',reducer);\nconst names={...manifest.own_declaration_and_namespace_map,...manifest.local_h_binder_map};");
replaceOnce("replacementCount!==99","replacementCount!==manifest.packed_manifest.encoded_literal_count");
replaceOnce("if(Buffer.byteLength(source)>524288)throw Error('Canonical size cap exceeded');","if(Buffer.byteLength(source)>524288)throw Error('Canonical size cap exceeded');\nif(manifest.candidate_stats.sha256&&sha256(source)!==manifest.candidate_stats.sha256)throw Error('V6 source hash does not match manifest');");
write('compact-parent-v6.mjs',script);
const result=JSON.parse(execFileSync(process.execPath,[path.join(here,'compact-parent-v6.mjs')],{encoding:'utf8'}));
manifest.candidate_stats={...result.parts,replacements:result.replacementCount,bytes:result.bytes,sha256:result.sha256,margin:524288-result.bytes,full_parent_verified:false};
write('transformation-v6-manifest.json',dump(manifest));
console.log(dump({status:'V6 derived and source generated; full parent unverified',script_sha256:sha(script),packed_sha256:sha(packedV6),manifest_sha256:sha(dump(manifest)),...manifest.candidate_stats}));
