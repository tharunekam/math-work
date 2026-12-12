#!/usr/bin/env node
/**
 * Read-only diagnostics for the exact ParentCandidateV7 snapshot.
 * Usage:
 *   node translate-diagnostic-v7.mjs --line 9709 --column 12
 *   node translate-diagnostic-v7.mjs --log compiler.log
 *   printf '%s\n' 'file.lean:9709:12: error: unknown identifier aC.sA' | node translate-diagnostic-v7.mjs
 *
 * Reads originals, manifests and candidate; never writes them or invokes Lean.
 * Reports original line provenance, nearest declaration and expanded identifiers.
 * Original columns are deliberately not claimed: whitespace and names changed.
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
const here=path.dirname(fileURLToPath(import.meta.url));
const args=process.argv.slice(2);
function option(name, fallback){const i=args.indexOf(name);return i<0?fallback:args[i+1];}
const inputDir=option('--inputs',fs.existsSync(path.join(here,'../originals/H1.lean'))?path.join(here,'../originals'):path.join(here,'inputs'));
const candidatePath=option('--candidate',path.join(here,'ParentCandidateV7.lean'));
const manifest=JSON.parse(fs.readFileSync(path.join(here,'transformation-v7-manifest.json'),'utf8'));
const packed=JSON.parse(fs.readFileSync(path.join(here,'packed-flat-v6-manifest.json'),'utf8'));
const candidate=fs.readFileSync(candidatePath,'utf8');
const expectedSHA='3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409';
const hash=s=>crypto.createHash('sha256').update(s).digest('hex');
if(hash(candidate)!==expectedSHA)throw Error('Candidate snapshot mismatch: this translator is for fixed V7 only.');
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
const names={...manifest.own_declaration_and_namespace_map,...manifest.local_h_binder_map};
const inverse=Object.fromEntries(Object.entries(names).map(([a,b])=>[b,a]));
inverse[manifest.special_names.decoder]='[packed-Nat-decoder]';
inverse[manifest.special_names.h1]='[H1 original OMA.solution]';
inverse[manifest.special_names.h2]='[H2 original OMA.solution]';
function expand(s){return s.replace(/[\p{L}\p{M}_][\p{L}\p{M}\p{N}_'!?]*/gu,t=>Object.hasOwn(inverse,t)?inverse[t]:t);}
const original={};const originalLines={};const declarationIndex={};
for(const part of ['Reducer','H1','H2']){
 const raw=fs.readFileSync(path.join(inputDir,part+'.lean'),'utf8');
 if(hash(raw)!==manifest.source_hashes[part].sha256)throw Error('Original source pin mismatch: '+part);
 original[part]=raw;originalLines[part]=raw.split('\n');
 const clean=E.strip(raw).split('\n');const decls=[];let namespaces=[];
 for(let i=0;i<clean.length;i++){
  const line=clean[i];
  const ns=line.match(/^\s*namespace\s+(\S+)/);
  const end=line.match(/^\s*end(?:\s+(\S+))?\s*$/);
  if(ns)namespaces.push(ns[1]);
  if(end&&namespaces.length){
   if(!end[1]||namespaces.at(-1)===end[1])namespaces.pop();
  }
  const d=line.match(/^\s*(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+([^\s({:]+)/);
  if(d)decls.push({line:i+1,name:[...namespaces,d[1]].join('.')});
 }
 declarationIndex[part]=decls;
}
const enc=Object.fromEntries(packed.entries.map(x=>[x.original,x]));
const provenance={};const parts=[];
for(const part of ['Reducer','H1','H2']){
 let lines=originalLines[part].map((text,i)=>({text,part,original_line:i+1}));
 if(part==='H2'){
  for(const row of [...manifest.shared_helpers.entries].sort((a,b)=>b.start_line-a.start_line)){
   const added=row.alias.endsWith('\n')?row.alias.slice(0,-1).split('\n'):row.alias.split('\n');
   lines.splice(row.start_line-1,row.end_line_exclusive-row.start_line,...added.map(text=>({
    text,part,original_line:row.start_line,original_end_line_exclusive:row.end_line_exclusive,
    shared_helper:{original:row.h2,reuses:row.h1,generated_alias:row.alias.trim()}
   })));
  }
 }
 for(const [before,after] of manifest.proof_term_repairs?.[part]??[]){
  const splitBlock=x=>x.endsWith('\n')?x.slice(0,-1).split('\n'):x.split('\n');
  const a=splitBlock(before),b=splitBlock(after);
  const hits=[];
  for(let i=0;i+a.length<=lines.length;i++)if(a.every((text,j)=>lines[i+j].text===text))hits.push(i);
  if(hits.length!==1)throw Error('Expected one source provenance repair: '+part);
  const start=hits[0],oldRows=lines.slice(start,start+a.length);
  const replacement=b.map((text,i)=>{
   const exact=oldRows.filter(r=>r.text===text);
   const originalRow=exact.length===1?exact[0]:oldRows[Math.min(i,oldRows.length-1)];
   return {...originalRow,text,source_repair:true};
  });
  lines.splice(start,a.length,...replacement);
 }
 lines=lines.filter(x=>!/^import .*$/.test(x.text));
 let s=lines.map(x=>x.text).join('\n');
 if(part==='H2')for(const[a,b]of manifest.explicit_unfold_fixes){
  if(s.split(a).length!==2)throw Error('Expected exactly one unfolding fix site');
  s=s.replace(a,b);
 }
 for(const repair of manifest.counted_proof_term_repairs[part]??[]){
  if(s.split(repair.before).length-1!==repair.count)throw Error('Counted source repair multiplicity mismatch: '+part);
  if(repair.before.split('\n').length!==repair.after.split('\n').length)throw Error('Counted repair changed line count');
  s=s.split(repair.before).join(repair.after);
 }
 if(part!=='Reducer')s=s.replace('theorem OMA.solution','theorem '+manifest.special_names[part.toLowerCase()]);
 s=E.rewrite(s,names);
 s=E.lex(s).map(t=>{
  if(t.kind==='num'&&Object.hasOwn(enc,t.text)&&enc[t.text].used)return '('+enc[t.text].expr+')';
  return t.kind==='symbol'&&Object.hasOwn(manifest.ascii_operators,t.text)?manifest.ascii_operators[t.text]:t.text;
 }).join('');
 s=E.strip(s);
 const uncompressed=s.split('\n');
 if(uncompressed.length!==lines.length)throw Error('Unexpected line count changing transformation');
 const nonempty=uncompressed.flatMap((line,i)=>line.trim()? [{...lines[i],transformed_line:line}]:[]);
 const result=E.minify(s);
 const outputLines=result.slice(0,-1).split('\n');
 if(nonempty.length!==outputLines.length)throw Error('Minifier did not preserve nonempty line provenance');
 provenance[part]=nonempty.map((x,i)=>({...x,candidate_text:outputLines[i]}));
 parts.push(result);
}
const header=candidate.slice(0,candidate.indexOf('private def '+manifest.special_names.decoder));
const decoder=E.minify(packed.decoder);
const tail=candidate.slice(candidate.lastIndexOf('\ntheorem OMA.solution'));
const recreated=header+decoder+parts.join('\n')+tail;
if(recreated!==candidate)throw Error('Provenance reconstruction does not equal the fixed candidate.');
function rowsOf(s,kind){
 const rows=s.split('\n');if(rows.at(-1)==='')rows.pop();
 return rows.map((candidate_text,i)=>({kind,candidate_text,fragment_line:i+1}));
}
const rows=[...rowsOf(header,'assembly/import'),...rowsOf(decoder,'packed Nat decoder'),
 ...provenance.Reducer,{kind:'separator',candidate_text:''},
 ...provenance.H1,{kind:'separator',candidate_text:''},
 ...provenance.H2,...rowsOf(tail,'parent assembly')];
const candidateLines=candidate.split('\n');if(candidateLines.at(-1)==='')candidateLines.pop();
if(rows.length!==candidateLines.length||rows.some((r,i)=>r.candidate_text!==candidateLines[i])){
 throw Error('Final line-by-line provenance binding failed.');
}
const limit=args.includes('--full-lines')?Infinity:1600;
const preview=s=>s.length>limit?s.slice(0,limit)+' ... [truncated; use --full-lines]':s;
function locate(line,column){
 if(!Number.isInteger(line)||line<1||line>rows.length)return {candidate_line:line,error:'Line outside fixed candidate',line_count:rows.length};
 const r=rows[line-1];
 const out={candidate_line:line,candidate_column:column??null,candidate_text:preview(r.candidate_text),expanded_candidate_text:preview(expand(r.candidate_text))};
 if(!r.part)return {...out,origin:r.kind,fragment_line:r.fragment_line??null};
 const near=declarationIndex[r.part].filter(d=>d.line<=r.original_line).at(-1)??null;
 return {...out,origin:r.part,original_file:path.join(inputDir,r.part+'.lean'),original_line:r.original_line,
  original_end_line_exclusive:r.original_end_line_exclusive??null,nearest_original_declaration:near,
  original_context:originalLines[r.part].slice(Math.max(0,r.original_line-3),r.original_line+2).map((text,i)=>({line:Math.max(1,r.original_line-2)+i,text:preview(text)})),
  shared_helper:r.shared_helper??null};
}
const lineArg=option('--line',null);
let guardLines=Number(option('--guard-lines',0));
let guardAfter=Number(option('--guard-after',2));
let log='',jsonInput=null;
if(args.includes('--diagnostics-json')){
 jsonInput=JSON.parse(fs.readFileSync(option('--diagnostics-json'),'utf8'));
 if(jsonInput.bindings?.candidate_sha256&&jsonInput.bindings.candidate_sha256!==expectedSHA)
  throw Error('Diagnostic artifact belongs to a different candidate snapshot.');
 const guardMetadata=jsonInput.trace_metadata??jsonInput;
 if(!args.includes('--guard-lines')&&!Array.isArray(jsonInput)&&Number.isInteger(guardMetadata.guard_inserted_lines)){
  guardLines=guardMetadata.guard_inserted_lines;guardAfter=guardMetadata.guard_insertion_after_line??guardAfter;
 }
}else if(args.includes('--log'))log=fs.readFileSync(option('--log'),'utf8');
else if(lineArg===null)log=fs.readFileSync(0,'utf8');
const positions=[];
function stockPosition(line,column,metadata={}){
 if(guardLines&&line>guardAfter&&line<=guardAfter+guardLines)
  return {line:null,column,compiled_line:line,guard:true,...metadata};
 return {line:guardLines&&line>guardAfter+guardLines?line-guardLines:line,column,compiled_line:guardLines?line:null,...metadata};
}
if(lineArg!==null)positions.push(stockPosition(Number(lineArg),option('--column',null)===null?null:Number(option('--column'))));
for(const m of log.matchAll(/(?:^|\n)([^\n]*?\.lean):(\d+):(\d+):/g))
 positions.push(stockPosition(Number(m[2]),Number(m[3]),{reported_path:m[1]}));
if(jsonInput){
 const diagnostics=Array.isArray(jsonInput)?jsonInput:jsonInput.diagnostics??jsonInput.records?.map(r=>({
  ...r.message,candidate_pos:r.source_pos?.source_line?{line:r.source_pos.source_line,column:r.source_pos.column}:undefined
 }));
 if(!Array.isArray(diagnostics))throw Error('Expected a Lean diagnostic array or object with diagnostics/records array');
 for(let i=0;i<diagnostics.length;i++){
  const d=diagnostics[i];
  if(args.includes('--errors-only')&&d.severity!=='error')continue;
  const metadata={diagnostic_index:d.diagnostic_index??i,reported_path:d.fileName??null,severity:d.severity??null,
   expanded_message:expand(String(d.data??d.message??''))};
  if(d.candidate_pos)positions.push({line:d.candidate_pos.line,column:d.candidate_pos.column,compiled_line:d.pos?.line??null,...metadata});
  else if(d.pos)positions.push(stockPosition(d.pos.line,d.pos.column,metadata));
 }
}
const unique=jsonInput?positions:[...new Map(positions.map(p=>[p.line+':'+p.column+':'+p.compiled_line,p])).values()];
const locations=unique.map(p=>p.guard?{
 origin:'stock checker inserted guard',compiled_line:p.compiled_line,compiled_column:p.column,
 reported_path:p.reported_path??null,diagnostic_index:p.diagnostic_index??null,expanded_message:p.expanded_message??null
}:{
 ...locate(p.line,p.column),compiled_line:p.compiled_line??null,reported_path:p.reported_path??null,
 diagnostic_index:p.diagnostic_index??null,severity:p.severity??null,expanded_message:p.expanded_message??null
});
const result={candidate_sha256:expectedSHA,candidate_line_count:rows.length,
 complete_line_provenance_verified:true,short_name_count:Object.keys(names).length+3,
 stock_guard:{inserted_lines:guardLines,inserted_after_candidate_line:guardAfter},
 expanded_diagnostic_text:log?expand(log):null,locations};
process.stdout.write(JSON.stringify(result,null,2)+'\n');
