#!/usr/bin/env node
// Deterministic lossless assembly for sess-20261211-2304-n2xr.
// Usage: node compact-parent-v6.mjs [originals-directory] [output.lean]
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
const here=path.dirname(fileURLToPath(import.meta.url));
const defaultInputs=fs.existsSync(path.join(here,'../originals/H1.lean'))?path.join(here,'../originals'):path.join(here,'inputs');
const inputDir=process.argv[2]??defaultInputs;
const outputPath=process.argv[3]??path.join(here,'ParentCandidateV6.lean');
const manifest=JSON.parse(fs.readFileSync(path.join(here,'transformation-v6-manifest.json'),'utf8'));
const packedText=fs.readFileSync(path.join(here,'packed-flat-v6-manifest.json'),'utf8');
const packed=JSON.parse(packedText);
const sha256=s=>crypto.createHash('sha256').update(s).digest('hex');
if(sha256(packedText)!==manifest.packed_manifest.sha256)throw Error('Packed V6 pin mismatch');
const E=(()=>{
function isStart(c){return !!c&&/[\p{L}\p{M}_]/u.test(c)}
function isCont(c){return !!c&&/[\p{L}\p{M}\p{N}_'!?]/u.test(c)}
function lex(s){let a=[],i=0;while(i<s.length){let j=i,c=s[i],kind;
if(/\s/.test(c)){while(i<s.length&&/\s/.test(s[i]))i++;kind="ws"}
else if(s.startsWith("--",i)){while(i<s.length&&s[i]!="\n")i++;kind="comment"}
else if(s.startsWith("/-",i)){let d=1;i+=2;while(i<s.length&&d){if(s.startsWith("/-",i)){d++;i+=2}else if(s.startsWith("-/",i)){d--;i+=2}else i++}if(d)throw Error("unterminated comment");kind="comment"}
else if(c=='"'){i++;while(i<s.length){let x=s[i++];if(x=="\\")i++;else if(x=='"')break}kind="string"}
else if(c=="«"){i++;while(i<s.length&&s[i]!="»")i++;i++;kind="quoted"}
else if(/[0-9]/.test(c)){i++;if(c=="0"&&(s[i]=="x"||s[i]=="X")){i++;while(i<s.length&&/[0-9a-fA-F_]/.test(s[i]))i++}else while(i<s.length&&/[0-9_]/.test(s[i]))i++;kind="num"}
else if(isStart(c)){i++;while(i<s.length&&isCont(s[i]))i++;kind="id"}
else if("()[]{}⟨⟩,;".includes(c)){i++;kind="punct"}
else {i++;while(i<s.length&&!/\s/.test(s[i])&&!isStart(s[i])&&!/[0-9]/.test(s[i])&&!"()[]{}⟨⟩,;\"«".includes(s[i])&&!s.startsWith("--",i)&&!s.startsWith("/-",i))i++;kind="symbol"}
a.push({kind,text:s.slice(j,i),start:j,end:i})}return a}
function strip(s){return lex(s).map(t=>t.kind=="comment" ? t.text.replace(/[^\n]/g," ") : t.text).join("")}
function minify(s,options={}){let ts=lex(s),out="",prev=null,n=ts.length;
for(let i=0;i<n;i++){let t=ts[i];if(t.kind=="comment")continue;
if(t.kind!="ws"){out+=t.text;prev=t;continue}
let next=null;for(let j=i+1;j<n;j++){if(!["comment","ws"].includes(ts[j].kind)){next=ts[j];break}}
if(t.text.includes("\n")){let indent=t.text.slice(t.text.lastIndexOf("\n")+1).length;if(options.indentHalf)indent=Math.ceil(indent/2);out=out.trimEnd()+"\n"+" ".repeat(indent);continue}
if(!prev||!next)continue;
const parts=lex(prev.text+next.text).filter(x=>!["ws","comment"].includes(x.kind)).map(x=>x.text);
let safe=parts.length==2&&parts[0]==prev.text&&parts[1]==next.text;
if(["(","[","{","⟨"].includes(next.text)||prev.text=="·"||next.text=="·"||(prev.kind=="num"&&next.kind=="id")||([")", "]", "}", "⟩"].includes(prev.text)&&["id","num","quoted"].includes(next.kind)))safe=false;
if([".","!","@","↑","⇑","↥","?","¬","∅","↓"].includes(next.text)||(["<",">","≤","≥"].includes(prev.text)&&next.kind=="id"))safe=false;
if(prev.text=="|"||next.text=="|")safe=false;
if(!safe)out+=" ";
}return out.replace(/^\s*\n/gm,"").trim()+"\n"}
function allIds(s){return new Set(lex(s).filter(t=>t.kind=="id").map(t=>t.text))}
function rewrite(s,map){return lex(s).map(t=>t.kind=="id"&&Object.hasOwn(map,t.text) ? map[t.text] : t.text).join("")}
function blankImports(s){return s.replace(/^import .*\n/gm,"")}
function ordinaryNames(s){return [...s.matchAll(/(?:^|\n)\s*(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z_0-9'.]*)/g)].map(m=>m[1].split(".").at(-1))}
function foreignSegments(s,ownNamespaces){const result=new Set();for(const m of s.matchAll(/\b([A-Za-z_][A-Za-z_0-9']*)\.([A-Za-z_][A-Za-z_0-9'.]*)/g)){if(!ownNamespaces.has(m[1])&&/^[A-Z]/.test(m[1])){for(const n of m[2].split("."))result.add(n)}}return result}
function makeNames(used){let a=[];for(let c=97;c<=122;c++)for(let d=65;d<=90;d++){let n=String.fromCharCode(c,d);if(!used.has(n))a.push(n)}for(let c=65;c<=90;c++)for(let d=97;d<=122;d++){let n=String.fromCharCode(c,d);if(!used.has(n))a.push(n)}return a}
return {lex,strip,minify,rewrite,allIds,blankImports,ordinaryNames,foreignSegments,makeNames};
})();
const original={};for(const part of ['Reducer','H1','H2']){
 const raw=fs.readFileSync(path.join(inputDir,part+'.lean'),'utf8');
 const pin=manifest.source_hashes[part];
 if(sha256(raw)!==pin.sha256||Buffer.byteLength(raw)!==pin.bytes)throw Error('Source pin mismatch: '+part);
 original[part]=raw;
}
let h2=original.H2;
for(const row of [...manifest.shared_helpers.entries].sort((a,b)=>b.start_chars-a.start_chars)){
 const block=h2.slice(row.start_chars,row.end_chars);
 if(sha256(block)!==row.original_block_sha256)throw Error('Shared-helper block mismatch: '+row.h2);
 h2=h2.slice(0,row.start_chars)+row.alias+h2.slice(row.end_chars);
}
for(const [a,b]of manifest.explicit_unfold_fixes){
 if(h2.split(a).length!==2)throw Error('Expected one unfolding site: '+a);
 h2=h2.replace(a,b);
}
for(const [a,b] of manifest.proof_term_repairs.H2){
 if(h2.split(a).length!==2)throw Error('Expected one H2 proof repair');
 h2=h2.replace(a,b);
}
let reducer=original.Reducer;
for(const [a,b] of manifest.proof_term_repairs.Reducer){
 if(reducer.split(a).length!==2)throw Error('Expected one reducer scope repair');
 reducer=reducer.replace(a,b);
}
function countedRepairs(part,source){
 for(const r of manifest.counted_proof_term_repairs[part]??[]){
  if(source.split(r.before).length-1!==r.count)throw Error('Counted repair multiplicity mismatch: '+part+' '+r.before);
  source=source.split(r.before).join(r.after);
 }
 return source;
}
h2=countedRepairs('H2',h2);reducer=countedRepairs('Reducer',reducer);
const names={...manifest.own_declaration_and_namespace_map,...manifest.local_h_binder_map};
const enc=Object.fromEntries(packed.entries.map(x=>[x.original,x]));
const fresh=manifest.special_names;
let replacementCount=0;const parts=[];const stats={};
for(const [part,raw] of [['Reducer',reducer],['H1',original.H1],['H2',h2]]){
 let s=E.blankImports(raw);
 if(part!=='Reducer'){
  if(s.split('theorem OMA.solution').length!==2)throw Error('Expected exactly one source solution');
  s=s.replace('theorem OMA.solution','theorem '+fresh[part.toLowerCase()]);
 }
 s=E.rewrite(s,names);
 s=E.lex(s).map(t=>{
  if(t.kind==='num'&&Object.hasOwn(enc,t.text)&&enc[t.text].used){replacementCount++;return '('+enc[t.text].expr+')';}
  if(t.kind==='symbol'&&Object.hasOwn(manifest.ascii_operators,t.text))return manifest.ascii_operators[t.text];
  return t.text;
 }).join('');
 s=E.minify(E.strip(s));stats[part]=Buffer.byteLength(s);parts.push(s);
}
const header="import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2\nimport Mathlib\n-- Credit: animeinc, lozeio, Sean McLellan (Oceanswave); H2: W878 / sess-20261210-0059-a615 (PR259847).\n-- Lossless source assembly by sess-20261211-2304-n2xr. Original attribution and immutable pins: transformation manifest.\n";
const tail="\ntheorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1 :=\n OMA.aA.main Js Jt\n";
const source=header+E.minify(packed.decoder)+parts.join('\n')+tail;
if(replacementCount!==manifest.packed_manifest.encoded_literal_count)throw Error('Unexpected encoded literal count');
if(Buffer.byteLength(source)>524288)throw Error('Canonical size cap exceeded');
if(manifest.candidate_stats.sha256&&sha256(source)!==manifest.candidate_stats.sha256)throw Error('V6 source hash does not match manifest');
fs.writeFileSync(outputPath,source);
process.stdout.write(JSON.stringify({output:outputPath,parts:stats,replacementCount,bytes:Buffer.byteLength(source),sha256:sha256(source),full_parent_verified:false},null,2)+'\n');
