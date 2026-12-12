#!/usr/bin/env node
// Optional reserve only: writes proof/patch/report files in this directory, never a candidate.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { lzBits } from '../encode-bits.mjs';
const here=path.dirname(fileURLToPath(import.meta.url)),base=path.dirname(here);
const hash=s=>crypto.createHash('sha256').update(s).digest('hex');
const pins={
 candidate:'8cc124a28e2ef4de67c9d5429cc495a1ce8103540b3d7a077b4e908a02580241',
 packed_manifest:'21a035d97634912fd509de10c5b59540ea6c5461a830d7014666397983b5d498',
 encoder:'6c20ba132f9ab1112aaedb401eeeb677f7032578d6969758c22cc61dd1bbd38a',
 h2:'943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2'
};
const candidate=fs.readFileSync(path.join(base,'ParentCandidateV5.lean'),'utf8');
const packedText=fs.readFileSync(path.join(base,'packed-flat-manifest.json'),'utf8');
const encoderText=fs.readFileSync(path.join(base,'encode-bits.mjs'),'utf8');
if(hash(candidate)!==pins.candidate||hash(packedText)!==pins.packed_manifest||hash(encoderText)!==pins.encoder)
 throw Error('Immutable V5 input pin mismatch');
const packed=JSON.parse(packedText);
if(packed.source_h2.sha256!==pins.h2)throw Error('Unexpected H2 pin');
const thresholds=[40,48,56,64,76,88,104];
const changed=[];
let proof='import Init\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+packed.decoder+'\n';
let predicted=candidate;
let saved=0;
for(let index=0;index<packed.entries.length;index++){
 const entry=packed.entries[index],binary=BigInt(entry.original).toString(2);
 const oldReplacement=entry.used?'('+entry.expr+')':entry.original;
 let best={cost:oldReplacement.length,expr:entry.expr,used:entry.used,threshold:76,ops:null};
 for(const threshold of thresholds){
  const ops=lzBits(binary,threshold);
  const expr='Jr 0 ['+ops.map(o=>o.kind==='lit'?'0,0x'+((1n<<BigInt(o.len))+BigInt('0x'+o.hex)).toString(16):o.len+','+o.distance).join(',')+']';
  if(threshold===76&&expr!==entry.expr)throw Error('Stored original encoder plan no longer reproduces');
  const cost=Math.min(expr.length+2,entry.original.length);
  if(cost<best.cost)best={cost,expr,used:expr.length+2<entry.original.length,threshold,ops};
 }
 if(best.cost===oldReplacement.length)continue;
 if(!best.used||!best.ops)throw Error('Improvement must be a real encoded replacement');
 let value=0n,prefixBits=0;
 for(const op of best.ops){
  let chunk;
  if(op.kind==='lit'){
   chunk=BigInt('0x'+op.hex);
   if(op.len<1||chunk<0n||chunk>=(1n<<BigInt(op.len)))throw Error('Invalid literal');
  }else{
   if(op.len<1||op.len>op.distance||op.distance>prefixBits)throw Error('Invalid backreference');
   chunk=(value>>BigInt(op.distance-op.len))% (1n<<BigInt(op.len));
  }
  value=(value<<BigInt(op.len))+chunk;prefixBits+=op.len;
 }
 if(value!==BigInt(entry.original))throw Error('Changed encoding does not replay exactly');
 if(predicted.split(oldReplacement).length!==2)throw Error('Expected exactly one complete old expression in fixed V5');
 const replacement='('+best.expr+')';
 predicted=predicted.replace(oldReplacement,replacement);
 const delta=oldReplacement.length-replacement.length;saved+=delta;
 changed.push({
  base_entry_index:index,original_sha256:hash(entry.original),original_hex_chars:entry.original.length,
  old_used:entry.used,new_used:true,threshold_bits:best.threshold,
  old_replacement_bytes:oldReplacement.length,new_replacement_bytes:replacement.length,
  bytes_saved:delta,operation_count:best.ops.length,new_expression:best.expr
 });
 proof+='theorem reserveIdentity'+String(index).padStart(3,'0')+' : ('+best.expr+') = '+entry.original+' := by decide +kernel\n';
}
const patch={
 session_id:'sess-20261211-2304-n2xr',status:'OPTIONAL_RESERVE_NOT_APPLIED',
 condition:'Use only if a concrete checker repair exceeds the remaining V5 source-size margin.',
 base_candidate_sha256:pins.candidate,base_candidate_bytes:Buffer.byteLength(candidate),
 base_packed_manifest_sha256:pins.packed_manifest,encoder_sha256:pins.encoder,h2_original_sha256:pins.h2,
 decoder_unchanged:true,search:{thresholds_bits:thresholds,retain_current_encoding_on_ties:true},
 entries:changed,changed_identity_count:changed.length,bytes_saved:saved,
 predicted_candidate_bytes:Buffer.byteLength(predicted),predicted_candidate_sha256:hash(predicted),
 predicted_cap_margin:524288-Buffer.byteLength(predicted),
 equality_source_sha256:hash(proof),no_candidate_written:true
};
if(Buffer.byteLength(candidate)-Buffer.byteLength(predicted)!==saved)throw Error('Saving count mismatch');
fs.writeFileSync(path.join(here,'threshold-reserve.json'),JSON.stringify(patch,null,2)+'\n');
fs.writeFileSync(path.join(here,'ReserveEqualities.lean'),proof);
process.stdout.write(JSON.stringify({changed:changed.length,saved,predicted_bytes:patch.predicted_candidate_bytes,predicted_sha256:patch.predicted_candidate_sha256,equality_source_sha256:patch.equality_source_sha256,base_candidate_unchanged:hash(fs.readFileSync(path.join(base,'ParentCandidateV5.lean')))==pins.candidate},null,2)+'\n');
