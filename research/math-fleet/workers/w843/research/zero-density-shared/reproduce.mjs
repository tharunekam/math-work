import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';

function shortenH4(source) {
  const lines = source.split("\n");
  function locate(s) {
    const i = lines.indexOf(s);
    if (i < 0 || i !== lines.lastIndexOf(s)) throw Error("unique namespace boundary required: " + s);
    return i;
  }
  const firstStart = locate("namespace Fleet687.ZeroFreeRegion");
  const firstEnd = locate("end Fleet687.ZeroFreeRegion");
  const secondStart = locate("namespace Fleet687.Ingham");
  const secondEnd = locate("end Fleet687.Ingham");
  if (!(firstStart < firstEnd && firstEnd < secondStart && secondStart < secondEnd)) throw Error("source order");
  const left = lines.slice(firstStart+1, firstEnd);
  const right = lines.slice(secondStart+1, secondEnd);
  let common = 0;
  while (common < left.length && left[common] === right[common]) ++common;
  if (common !== 233 || left[common-1] !== "section" ||
      right.slice(0,common-1).some(s => s.trim() && !/^(open |alias )/.test(s))) {
    throw Error("shared prefix contains more than aliases and scoped opens");
  }
  function declarations(body) {
    const stack = [];
    const entries = new Map();
    for (let i=0; i<body.length; ++i) {
      const line=body[i];
      if (/^namespace /.test(line)) { stack.push(line.slice(10).trim()); continue; }
      if (/^(noncomputable )?section(?: .*)?$/.test(line)) { stack.push(null); continue; }
      if (/^end(?: [^ ]+)?$/.test(line)) {
        if (!stack.length) throw Error("unbalanced section");
        stack.pop(); continue;
      }
      const m=line.match(/^(?:(?:noncomputable|private|protected) )*(theorem|lemma|abbrev|def|instance|structure|class|inductive)\s+([\p{L}\p{M}\p{N}_.'₀-₉]+)/u);
      if (!m) continue;
      const name=[...stack.filter(s=>s!==null),m[2]].join(".");
      let j=i+1;
      while (j<body.length && (!body[j].trim() || /^\s/.test(body[j]) || /^(?:\| |where$|:=|by$)/.test(body[j]))) ++j;
      if (entries.has(name)) throw Error("duplicate within one source section: "+name);
      entries.set(name,{first:i,after:j,body:body.slice(i,j).join("\n").replace(/\n+$/, "")+"\n"});
    }
    if(stack.length) throw Error("unclosed section");
    return entries;
  }
  const initial=declarations(left), repeated=declarations(right), remove=new Set(), shared=[];
  for (const [name,item] of repeated) {
    const original=initial.get(name);
    if (!original) continue;
    if (original.body!==item.body || /^(set_option|attribute|@\[)/.test(right[item.first-1]||"")) {
      throw Error("overlap was not an unmodified unattached declaration: "+name);
    }
    for(let i=item.first; i<item.after; ++i) remove.add(i);
    shared.push({name,sourceLines:[firstStart+original.first+2,secondStart+item.first+2],code:original.body});
  }
  if (initial.size!==252 || repeated.size!==183 || shared.length!==66) throw Error("declaration census changed");
  const kept=right.slice(common-1).filter((_,j)=>!remove.has(j+common-1));
  const footer=lines.slice(secondEnd+1).join("\n");
  if ((footer.match(/Fleet687\.Ingham/g)||[]).length!==1) throw Error("unexpected public interface");
  const text=lines.slice(0,firstEnd).join("\n")+"\n\n"+kept.join("\n")+"\nend Fleet687.ZeroFreeRegion\n"+
    footer.replace("Fleet687.Ingham.É.w843_density_exact","Fleet687.ZeroFreeRegion.É.w843_density_exact");
  return {source:text,shared,prefixLines:common-1};
}

const [packet,output]=process.argv.slice(2);
if(!packet || !output) throw Error('usage: node reproduce.mjs ORIGINAL_PACKET OUTPUT');
const here=dirname(fileURLToPath(import.meta.url));
const sha=source=>createHash('sha256').update(source).digest('hex');
const inputs=JSON.parse(readFileSync(join(packet,'manifest.json'),'utf8'));
const expected=JSON.parse(readFileSync(join(here,'manifest.json'),'utf8'));
const audit=JSON.parse(readFileSync(join(here,'declarations.json'),'utf8'));
mkdirSync(output,{recursive:true});
for(const [key,entry] of Object.entries(inputs.sha256_utf8_files)){
  const data=readFileSync(join(packet,key+'.lean'),'utf8');
  if(sha(data)!==entry.sha256 || Buffer.byteLength(data)!==entry.bytes) throw Error('original '+key);
  let changed=data;
  if(key==='H4'){
    if(sha(data)!==audit.original.sha256) throw Error('input H4 changed');
    const result=shortenH4(data);
    if(result.prefixLines!==audit.identical_header_lines) throw Error('header changed');
    const declarations=result.shared.map(v=>({name:v.name,original_line_pair:v.sourceLines,sha256:sha(v.code)}));
    if(JSON.stringify(declarations)!==JSON.stringify(audit.shared_declarations)) throw Error('declaration audit changed');
    changed=result.source;
    if(changed!==readFileSync(join(here,'H4.lean'),'utf8')) throw Error('frozen source differs');
  }
  if(sha(changed)!==expected.sha256_utf8_files[key].sha256 || Buffer.byteLength(changed)!==expected.sha256_utf8_files[key].bytes)
    throw Error('replayed source mismatch: '+key);
  writeFileSync(join(output,key+'.lean'),changed);
}
writeFileSync(join(output,'manifest.json'),readFileSync(join(here,'manifest.json')));
console.log(JSON.stringify({source:audit.original,shared:audit.shared_declarations.length,checked:audit.short,canonical:expected.base}));
