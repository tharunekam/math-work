/** Select the declarations required by a self-contained graph certificate. */
function parseInputs(sources, groupCount=42){
 const nsPattern=/^namespace ([\w.]+)\n([\s\S]*?)^end \1[ \t]*$/gm;
 const blocks=[...sources[0].matchAll(nsPattern)];
 if(blocks.length!==groupCount)throw Error("unexpected namespace layout");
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

function assemble(sources,parsed,classified,standalone=false){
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
 for(let i=2;i<sources.length;i++){
  const retain=standalone ? leaves[i] : new Set([...leaves[i]].filter(k=>!maths.has(k)));
  const start=sources[i].indexOf("\n"),doc=sources[i].indexOf("-/",start)+2;
  output.push(sources[i].slice(0,start)+"\n"+imports.join("\n")+sources[i].slice(start,doc)+"\n\n"+selected(retain,false)+sources[i].slice(doc));
 }
 return output;
}

function shareShort(source,parent){
const parse=s=>[...s.matchAll(/^namespace ([\w.]+)\n([\s\S]*?)^end \1[ \t]*$/gm)].flatMap(b=>{const ins=b.index+b[0].indexOf("\n")+1,entries=[...b[2].matchAll(/^(?:(?:private|noncomputable|protected|partial) +)*(def|abbrev|structure|inductive|theorem|lemma) +([\w.']+)/gm)];return entries.map((m,i)=>({ns:b[1],n:m[2],kind:m[1],start:ins+m.index,end:ins+(entries[i+1]?.index??b[2].length),body:b[2].slice(m.index,entries[i+1]?.index??b[2].length)}))});
const strip=s=>s.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ").replace(/\s+/g," ").trim();
const nodes=parse(source),srcNodes=new Map(nodes.map(p=>[p.ns+"."+p.n,p])),original=new Map(parse(parent).map(p=>[p.ns+"."+p.n,p]));
const groups={},edits=[];const modules=["W402Short","Erdos64ShortCycles"];
for(const p of nodes){if(!modules.includes(p.ns))continue;const canonical=p.ns==="W402Short"?"W402":"Erdos64BoundedCycles",extern=original.get(canonical+"."+p.n),first=srcNodes.get("W402Short."+p.n);let from=null;
if(extern&&extern.kind==="theorem"&&!extern.body.startsWith("private ")&&p.kind==="theorem"&&strip(extern.body).split(":=")[0]===strip(p.body).split(":=")[0])from=canonical;
else if(p.ns==="Erdos64ShortCycles"&&first&&first.start<p.start&&!first.body.startsWith("private ")&&strip(first.body)===strip(p.body))from="W402Short";
if(!from)continue;groups[from]??=[];groups[from].push(p.n);edits.push({...p,from});}
let out=source;for(const e of edits.reverse())out=out.slice(0,e.start)+"export "+e.from+" ("+e.n+")\n\n"+out.slice(e.end);
out=out.replace(/(export ([\w.]+) \([^\n()]+\))(?:\n\nexport \2 \([^\n()]+\))+/g,(s,first,ns)=>"export "+ns+" ("+[...s.matchAll(/\(([^()]+)\)/g)].map(x=>x[1]).join(" ")+")");
return {source:out,groups,bytes:Buffer.byteLength(out)};}

export { parseInputs, classify, assemble, shareShort };
