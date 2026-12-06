/** Split the verified mathematical reductions from executable graph certificates.
 * The finite distance namespaces are retained byte for byte.  Every resulting
 * module is submitted to the original canonical linter and stock Lean checker.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join, dirname } from "node:path";

function parseInputs(sources){
 const nsPattern=/^namespace ([\w.]+)\n([\s\S]*?)^end \1[ \t]*$/gm;
 const blocks=[...sources[0].matchAll(nsPattern)];
 if(blocks.length!==42)throw Error("unexpected namespace layout");
 const last=blocks.pop(), ds=[], opens=[], names=new Set();
 for(const [group,b] of blocks.entries()){
  const entries=[...b[2].matchAll(/^(?:(?:private|noncomputable|protected|partial) +)*(def|abbrev|structure|inductive|theorem|lemma) +([\w.']+)/gm)];
  const start=entries.map(m=>{
   let j=m.index;
   while(j>0){
    const before=b[2].slice(0,j).trimEnd();
    if(before.endsWith("-/")){j=before.lastIndexOf("/-");continue;}
    const opt=before.match(/(?:^|\n)(set_option[^\n]* in|@\[[^\n]*\])$/);
    if(opt){j=before.length-opt[1].length;continue;}
    break;
   }
   return j;
  });
  opens[group]=b[2].slice(0,start[0]).trim();
  for(const [i,m] of entries.entries()){
   const name=b[1]+"."+m[2];
   if(names.has(name))throw Error("duplicate "+name);
   names.add(name);
   ds.push({name,ns:b[1],group,kind:m[1],src:b[2].slice(start[i],start[i+1]??b[2].length).trim()});
  }
 }
 return {nsPattern,blocks,last,ds,opens};
}

function classify(sources,parsed){
 const {nsPattern,last,ds}=parsed, index=new Map(ds.map(d=>[d.name,d]));
 function refs(body,ns){
  const result=new Set(),parts=ns.split(".");
  const text=body.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ").replace(/0x[\dA-Fa-f]+/g,"0");
  for(const m of text.matchAll(/[a-zA-Z_][\w'.]*/g)){
   const token=m[0].replace(/\.+$/,"");let resolved=false;
   for(let i=parts.length;i>=0&&!resolved;i--){
    const prefix=parts.slice(0,i);
    for(let t=token;t;t=t.includes(".")?t.slice(0,t.lastIndexOf(".")):""){
     const key=[...prefix,t].join(".");
     if(index.has(key)){if(t!=="closed"||!/(?:\(closed\s*:|\bhave closed\s*:)/.test(text))result.add(key);resolved=true;break;}
    }
   }
   if(token.split(".").pop()==="action"){
    for(let i=parts.length;i>=0;i--){
     const key=[...parts.slice(0,i),"SearchRow","action"].join(".");
     if(index.has(key)){result.add(key);break;}
    }
   }
  }
  return result;
 }
 for(const d of ds){d.deps=refs(d.src,d.ns);d.deps.delete(d.name);}
 function closure(seeds){
  const seen=new Set();
  function add(name){if(seen.has(name))return;seen.add(name);index.get(name).deps.forEach(add);}
  seeds.forEach(add);return seen;
 }
 const leaves=sources.map((s,i)=>{
  const wanted=new Set();
  if(i>=2){for(const block of s.matchAll(nsPattern)){for(const k of refs(block[2],block[1]))wanted.add(k);}}
  return closure(wanted);
 });
 const root=closure(refs(last[2],last[1]));
 const needed=new Set([...root,...leaves.flatMap(xs=>[...xs])]);
 const mathKinds=["lemma","theorem"];
 const maths=new Set(ds.filter(d=>needed.has(d.name)&&mathKinds.includes(d.kind)&&[...closure([d.name])].every(k=>mathKinds.includes(index.get(k).kind)||k.endsWith(".Dyadic"))).map(d=>d.name));
 const bad=[...root].filter(k=>!maths.has(k)&&!k.endsWith(".Dyadic"));
 if(bad.length)throw Error("non-theorem in the root: "+bad.join(", "));
 return {leaves,maths,root};
}

function assemble(sources,parsed,classified){
 const {ds,opens,blocks,last}=parsed,{leaves,maths}=classified;
 function selected(set,expand){
  const parts=[];
  for(const [group,b] of blocks.entries()){
   const decls=ds.filter(d=>d.group===group&&set.has(d.name));if(!decls.length)continue;
   const bodies=decls.map(d=>expand?d.src.replace(/^private (theorem|lemma) /gm,"$1 ").replace(/\b(?:W402\.|Erdos64BoundedCycles\.)?Dyadic ([GHJK])\b/g,"(∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ $1)"):d.src);
   parts.push(["namespace "+b[1],opens[group],...bodies,"end "+b[1]].filter(Boolean).join("\n\n"));
  }
  return parts.join("\n\n");
 }
 const imports=sources[0].split("\n").filter(l=>l.startsWith("import Mathlib."));
 const output=[sources[0].slice(0,blocks[0].index)+selected(maths,true)+"\n\n"+last[0].trimEnd()+"\n",sources[1]];
 for(let i=2;i<7;i++){
  const retain=new Set([...leaves[i]].filter(k=>!maths.has(k)));
  const start=sources[i].indexOf("\n"),doc=sources[i].indexOf("-/",start)+2;
  output.push(sources[i].slice(0,start)+"\n"+imports.join("\n")+sources[i].slice(start,doc)+"\n\n"+selected(retain,false)+sources[i].slice(doc));
 }
 return output;
}
const [worker, destination] = process.argv.slice(2);
assert.ok(worker && destination, "expected worker and destination directories");
const manifest = JSON.parse(readFileSync(join(worker, "checker/growth-packet.json")));
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const sources = manifest.files.map(entry => {
 const raw = readFileSync(join(worker, entry.source));
 assert.equal(digest(raw), entry.sha256);
 assert.equal(raw.length, entry.bytes);
 return raw.toString("utf8");
});
const parsed = parseInputs(sources);
const selection = classify(sources, parsed);
const modules = assemble(sources, parsed, selection);
for (const file of manifest.files) {
 const raw = Buffer.from(modules[file.index]);
 assert.ok(raw.length <= 512 * 1024);
 const path = join(destination, file.path);
 mkdirSync(dirname(path), { recursive: true });
 writeFileSync(path, raw);
}
console.log(JSON.stringify({
 shared_mathematical_theorems: [...selection.maths],
 files: manifest.files.map(entry => ({ path: entry.path, bytes: Buffer.byteLength(modules[entry.index]), sha256: digest(modules[entry.index]) }))
}, null, 2));
