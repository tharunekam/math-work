'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const core=require('../compact-terminal-profiles/render.cjs');

function scopedProofModules(profile, rendered, decoder, limit=240000) {
 const ns="OMA.W315FirstRed.Window.Fast.HuffmanProfile"+profile;
 const codeNS="OMA.W315FirstRed.Window.Fast.Compressed", uniqueNS=codeNS+profile;
 const prefix="GreenH3Profile"+profile, modules={};
 const digestBound=(x,why)=>{if(!x)throw Error(why)};
 const text=rendered.replaceAll(codeNS,uniqueNS);
 const begin="private theorem part",at=text.indexOf(begin),close=text.indexOf("theorem closed :");
 digestBound(at>0&&close>at&&text.startsWith("namespace "+ns+"\n"),"Changed semantic namespace");
 const defText=text.slice(0,at).replaceAll("private def board","def board");
 const declarations=Array.from(text.slice(at,close).matchAll(/^private theorem part(\d+) : Dead board(\d+) :=\n  (.+)$/gm));
 digestBound(declarations.length>0&&declarations.every(m=>m[1]===m[2]),"Unparsed typed proof");
 digestBound(declarations.map(m=>m[0]).join("\n")===text.slice(at,close).trim(),"Unexpected content between proof rows");
 const basis=prefix+"Boards";
 modules[basis]={imports:["GreenTerminalProfiles"],source:"prelude\nimport GreenTerminalProfiles\n\nset_option exponentiation.threshold 1024\n"+decoder.replaceAll(codeNS,uniqueNS)+"\n"+defText+"end "+ns+"\n"};
 const owner=new Map(),local=new Set(),deps=new Set();let group=[],size=0,num=0;
 function flush(){
  if(!group.length)return;
  const name=prefix+"Terms"+String(num++).padStart(3,"0"),imports=[...new Set([basis,...deps])];
  const src="prelude\n"+imports.map(n=>"import "+n).join("\n")+"\n\nnamespace "+ns+"\nopen "+uniqueNS+"\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\n"+group.join("\n")+"\nend "+ns+"\n";
  digestBound(src.length<=limit+4096,"Oversized emitted group "+name);
  modules[name]={imports,source:src};
  for(const k of local)owner.set(k,name);
  group=[];size=0;local.clear();deps.clear();
 }
 for(const m of declarations){
  const k=m[1],expr=m[3],row=m[0].replace("private theorem","theorem");
  if(size+row.length>limit&&group.length)flush();
  for(const ref of expr.replace(/"[^"]*"/g,"").matchAll(/\bpart(\d+)\b/g)){
   if(local.has(ref[1]))continue;
   const other=owner.get(ref[1]);digestBound(other,"Referenced unbuilt proof "+ref[1]);deps.add(other);
  }
  digestBound(!local.has(k)&&!owner.has(k),"Duplicate opaque proof "+k);
  local.add(k);group.push(row);size+=row.length+1;
 }
 flush();
 const last=owner.get("0");digestBound(last,"No root proof");
 const closed=prefix+"Closed",end=text.slice(close);
 digestBound(end.trimEnd().endsWith("end "+ns),"Incorrect closing namespace");
 modules[closed]={imports:[last],source:"prelude\nimport "+last+"\nnamespace "+ns+"\n"+end+"\n#print axioms "+ns+".closed\n"};
 const original=new Map(declarations.map(m=>[m[1],m[3]])),seen=new Set(),known=new Set(["GreenTerminalProfiles"]);
 for(const [name,value] of Object.entries(modules)){
  digestBound(value.imports.every(n=>known.has(n)),"Invalid dependency sequence for "+name);
  digestBound(value.source.length<524288,"Source exceeds file limit "+name);
  for(const term of value.source.matchAll(/^theorem part(\d+) : Dead board(\d+) :=\n  (.+)$/gm)){
   digestBound(!seen.has(term[1])&&term[1]===term[2]&&term[3]===original.get(term[1]),"Term changed during division");
   seen.add(term[1]);
  }
  known.add(name);
 }
 digestBound(seen.size===original.size,"Missing original proof");
 return modules;
}
async function reproduce(profileFile, output){
 const m=JSON.parse(fs.readFileSync(profileFile,'utf8'));
 const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
 const {out,terminal}=await core.certifiedTrace(m.profile);
 const binary=Buffer.alloc(out.length*2);
 for(let i=0;i<out.length;i++)binary.writeUInt16LE(out[i],i*2);
 if(out.length!==m.nodes||terminal!==m.terminal||hash(binary)!==m.prior_trace_sha256)throw Error('Original geometric trace differs');
 const book=core.dictionary([out]),rendered=core.renderer(m.profile,out,book,m.max_ground_nodes,m.opaque_region_characters);
 const audit=core.auditPrintedProfile(rendered.source,book);
 if(JSON.stringify(audit)!==JSON.stringify(m.checked_emitted_geometry))throw Error('Independent geometric proof audit differs');
 const modules=scopedProofModules(m.profile,rendered.source,core.leanReader(book),m.chunk_source_limit);
 if(JSON.stringify(Object.keys(modules))!==JSON.stringify(Object.keys(m.modules)))throw Error('Different proof inventory');
 fs.mkdirSync(output,{recursive:true});
 for(const [name,mod] of Object.entries(modules)){
  const b=Buffer.from(mod.source,'utf8'),spec=m.modules[name];
  if(JSON.stringify(mod.imports)!==JSON.stringify(spec.imports)||b.length!==spec.bytes||b.length>524288||hash(b)!==spec.sha256)throw Error('Mismatched source module '+name);
  fs.writeFileSync(path.join(output,name+'.lean'),b);
 }
 return {profile:m.profile,modules:Object.keys(modules).length,trace_sha256:hash(binary),...audit};
}
if(require.main===module){
 const [manifest,out]=process.argv.slice(2);
 if(!out)throw Error('Usage: node render.cjs PROFILE_MANIFEST OUTPUT_DIRECTORY');
 reproduce(manifest,out).then(report=>console.log(JSON.stringify(report))).catch(e=>{console.error(e);process.exitCode=1});
}
module.exports={scopedProofModules,reproduce};
