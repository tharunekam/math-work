"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
function modularGreenCases(orig,single,portable,caseIndex) {
 const cap=(b,m)=>{if(!b)throw Error(m)},old="OMA.W315FirstRed",base="OMA.GreenP110Checked",spec="OMA.GreenP110Cases",space=base+".Case"+caseIndex;
 const first=portable.indexOf("\ntheorem br "),pend=portable.indexOf("private def packet",first);
 const splitAt=single.indexOf("private def clipped "),seed=single.indexOf("def red0 : Nat"),finish=single.indexOf("\nend "+old,seed);
 cap(first>0&&pend>first&&splitAt>0&&seed>splitAt&&finish>seed,"Portable or single-source anchors");
 const ns=orig.indexOf("namespace OMA.W315P110Partition\n"),end=orig.indexOf("theorem main : H1 → H2 → H3 → H4",ns);
 cap(ns>0&&end>ns,"Registered partition definitions");
 const prefix=portable.slice(0,pend).replace("import Init.Omega\n","import Init.Omega\nimport Init.Data.List.Lemmas\n").replaceAll(old,base);
 const scalar=single.slice(splitAt,seed).replace("private lemma chunk","theorem chunk");
 cap(scalar.includes("theorem chunk (fuel tape : Nat)")&&!scalar.includes("private lemma chunk"),"Missing actual chunk rule");
 const modules={},deps={},decls={},tag="GreenP110H"+caseIndex;
 function add(n,d,t,ds){cap(!modules[n],"Duplicate module "+n);modules[n]=t;deps[n]=d;decls[n]=ds}
 add("GreenP110Kernel",[],prefix+scalar+"\n#print axioms "+base+".chunk\nend "+base+"\n",[base+".chunk"]);
 add("GreenP110Specs",[],"prelude\nimport Init\n"+orig.slice(ns,end).replace("OMA.W315P110Partition",spec)+"end "+spec+"\n",[]);
 const body=single.slice(seed,finish), re=/set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\nprivate theorem (segment\d+_\d+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\s*\(chunk (\d+) (0x[0-9a-f]+|[0-9]+)\)\n/g;
 const terms=[...body.matchAll(re)];const expected={1:292,2:291,4:263};cap(terms.length===expected[caseIndex]&&new Set(terms.map(a=>a[1])).size===terms.length,"Wrong original guard count");
 const glue=body.replace(re,"").replaceAll("  by_contra hn\\n","  refine Classical.byContradiction (fun hn => ?_)\\n");const uses=[...glue.matchAll(/\bsegment\d+_\d+\b/g)].map(a=>a[0]);cap(uses.length===terms.length&&new Set(uses).size===uses.length&&uses.every(n=>terms.some(a=>a[1]===n)),"Original proof must use all guards exactly once");
 const group=[];for(let i=0;i<terms.length;i+=4){const piece=terms.slice(i,i+4),name=tag+"Block"+String(group.length).padStart(3,"0");group.push(name);const ds=piece.map(a=>space+"."+a[1]);const src=piece.map(a=>a[0].replace("private theorem ","theorem ")).join("\n");
  add(name,["GreenP110Kernel"],"prelude\nimport GreenP110Kernel\nset_option exponentiation.threshold 1024\nnamespace "+space+"\n"+src+"\nend "+space+"\n"+ds.map(x=>"#print axioms "+x).join("\n")+"\n",ds);}
 const final0=single.slice(finish+("\nend "+old).length).trim();
 const originalTarget="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H"+caseIndex;
 cap(final0.startsWith("theorem OMA.solution : "+originalTarget+" :="),"Wrong original endpoint");
 const final=base+".case"+caseIndex+"_verified",decl=final0.replace("theorem OMA.solution : "+originalTarget,"theorem "+final+" : "+spec+".H"+caseIndex).replaceAll(old+".goal",space+".goal");
 const ds=["GreenP110Specs",...group];const join="prelude\n"+ds.map(n=>"import "+n+"\n").join("")+"set_option exponentiation.threshold 1024\nnamespace "+space+"\n\n"+glue+"\nend "+space+"\n\n"+decl+"\n#print axioms "+final+"\n";
 add(tag+"Closed",ds,join,[final]);return{modules,deps,decls,root:tag+"Closed",target:final,original_target:originalTarget,guards:terms.length,source_terms:terms.map(x=>[x[1],x[2],x[3],Number(x[4]),x[5].length]),shards:group.length};
}
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const [role,wholeFile,singleFile,coreFile,out] = process.argv.slice(2);
const c=Number(role), pins={"original":"78cebda6dd7911655f16c08fc82d3e241363ee3e814ca143836596238e0d9c0d","portable":"e9d60b27116dbfc9d7f5181152a706fcee109fee98f74cf4ae1f83ec113eb8d5","cases":{"1":"85c7e65add55b7965b690a42ec715f76e2b2d8ac4c8372ec89e6f0d25bac3145","2":"e67889aee87b0d8fcc630e39a7e5681bd1d1f5ee2d08edead2ea77cac7e8065d","4":"d2972cb02c2e60727c8d2890fba1c13edd69b6b0f6b4929398187c00ca2a1df4"}};
const read=(file,expected)=>{const data=fs.readFileSync(file);if(sha(data)!==expected)throw Error("Wrong original bytes "+file);return data.toString("utf8");};
const m=modularGreenCases(read(wholeFile,pins.original),read(singleFile,pins.cases[c]),read(coreFile,pins.portable),c);
fs.mkdirSync(out);
const names=Object.keys(m.modules);
for(const n of names)fs.writeFileSync(path.join(out,n+".lean"),m.modules[n]);
const production={root:m.root,target:m.target,original_target:m.original_target,guards:m.guards,groups:m.shards,graph:m.deps,declarations:m.decls,source_modules:Object.fromEntries(names.map(n=>[n,sha(m.modules[n])]))};
fs.writeFileSync(path.join(out,"inventory.json"),JSON.stringify(production,null,2)+"\n");
