"use strict";

// Compute a conservative dependency closure in this pinned, flat donor file.
// Every top-level command must belong to the known grammar. Keep anonymous
// type-class instances in each retained namespace for elaboration.
function trimDonor(source,roots) {
  const all=[],blocks=[],byName=new Map(),nsKnown=new Set(),pending=[];
  let current=null,decl=null,options=[];
  const names=s=>s.match(/[\p{L}_][\p{L}\p{M}\d_']*(?:\.[\p{L}_][\p{L}\p{M}\d_']*)*/gu)||[];
  for(const line of source.trimEnd().split("\n")){
    if(line==="section"){if(current)throw Error("Nested section");current={open:[],ns:null,decls:[]};blocks.push(current);continue;}
    if(!current){if(line.trim())throw Error("Unscoped donor command");continue;}
    if(line.startsWith("open ")){current.open.push(...line.slice(5).split(/\s+/));continue;}
    if(line.startsWith("namespace ")){current.ns=line.slice(10);nsKnown.add(current.ns);continue;}
    if(line==="end"){current=null;decl=null;options=[];continue;}
    if(line.startsWith("end ")){if(line.slice(4)!==current.ns)throw Error("Unbalanced namespace");decl=null;continue;}
    if(line.startsWith("set_option ")){if(!line.endsWith(" in"))throw Error("Unscoped option");options.push(line);continue;}
    const m=line.match(/^(?:(?:private|noncomputable|protected)\s+)*(theorem|lemma|def|abbrev|structure|instance)\s+([\p{L}_][\p{L}\p{M}\d_']*)?/u);
    if(m){
      const local=m[2]||("$instance"+all.length),qualified=current.ns+"."+local;
      if(byName.has(qualified))throw Error("Duplicate declaration "+qualified);
      decl={name:qualified,local,ns:current.ns,open:current.open.slice(),kind:m[1],body:[...options,line],depends:[]};
      all.push(decl);current.decls.push(decl);byName.set(qualified,decl);options=[];continue;
    }
    if(!line.trim()){if(decl)decl.body.push("");continue;}
    if(/^\s/.test(line)&&decl){decl.body.push(line);continue;}
    throw Error("Unrecognized donor command "+line.slice(0,90));
  }
  for(const d of all){
    const earlierScopes=[d.ns,...d.open];const found=new Set();
    for(const word of names(d.body.join("\n"))){
      if(byName.has(word))found.add(word);
      const head=word.split(".")[0];for(const s of earlierScopes)if(byName.has(s+"."+head))found.add(s+"."+head);
    }
    found.delete(d.name);d.depends=[...found];
  }
  const keep=new Set();
  function visit(q){
    if(keep.has(q))return;
    const d=byName.get(q);if(!d)throw Error("Unknown root "+q);keep.add(q);
    for(const name of d.depends)visit(name);
    for(const i of all)if(i.ns===d.ns&&i.kind==="instance"&&!keep.has(i.name))visit(i.name);
  }
  roots.forEach(visit);
  const liveNS=new Set([...keep].map(q=>byName.get(q).ns));
  const rendered=[];
  for(const b of blocks){const items=b.decls.filter(d=>keep.has(d.name));if(!items.length)continue;
    const opens=b.open.filter(q=>!nsKnown.has(q)||liveNS.has(q));
    rendered.push("section",...(opens.length?["open "+opens.join(" ")]:[]),"namespace "+b.ns,
      ...items.map(d=>d.body.join("\n").trimEnd()),"end "+b.ns,"end","");
  }
  return {source:rendered.join("\n")+"\n",kept:all.filter(d=>keep.has(d.name)).map(d=>d.name),
    removed:all.filter(d=>!keep.has(d.name)).map(d=>d.name),liveNS:[...liveNS]};
}
module.exports={trimDonor};