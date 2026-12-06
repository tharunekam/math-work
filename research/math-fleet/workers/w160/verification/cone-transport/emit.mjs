import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import {replay} from "./replay-core.mjs";

function emitRoot(plan, polytope, triangulation, group, maxLeaves=6) {
 const n=plan.root,order=Object.keys(plan.matrices).sort((a,b)=>a.localeCompare(b,"en",{numeric:true})),N=order.length;
 const base="W160C"+n, ns="W160Conic"+n,files={}, build=[];
 const array=x=>"#["+x.join(", ")+"]",packed=id=>array(triangulation.simplices[id].map(j=>polytope.vertices[j].reduce((s,v,k)=>s+(BigInt(v*256)<<BigInt(k*14)),0n).toString()));
 const chartModule=base+"Charts",header="namespace "+ns+"\nopen W160TenPacket W160TenMeaning W160TenCover W160TenCones\nopen scoped BigOperators\nset_option maxRecDepth 64000\nset_option maxHeartbeats 0\n\n",foot="\nend "+ns+"\n";
 const imports=[...new Set(order.map(k=>plan.matrices[k].donor))].sort((a,b)=>a-b);
 let s="import TenCones\n"+imports.map(d=>"import Root"+d).join("\n")+"\n\n"+header;
 s+="def rootWeights : Array ℕ := "+packed(n)+"\n\n";
 const acts=[...new Set(order.map(k=>plan.matrices[k].action))];for(const act of acts){s+="private def f"+act+" : V → V := !["+group.automorphisms[act].join(", ")+"]\nprivate def perm"+act+" : V ≃ V where\n  toFun := f"+act+"\n  invFun := f"+act+"\n  left_inv := by intro i; fin_cases i <;> rfl\n  right_inv := by intro i; fin_cases i <;> rfl\n\n";}
 for(const [i,k] of order.entries()){const m=plan.matrices[k];s+="private def source"+i+" : Array ℕ := "+packed(m.donor)+"\nprivate def coeff"+i+" : Array (Array ℤ) := "+array(m.m.map(array))+"\nprivate def chart"+i+" : Chart where\n  source := source"+i+"\n  permutation := perm"+m.action+"\n  denominator := "+m.D+"\n  coefficients := fun i k => (coeff"+i+"[i.val]!)[k.val]!\n\nprivate theorem honest"+i+" : Honest rootWeights chart"+i+" :=\n  ⟨by decide +kernel, by decide +kernel, by decide +kernel, W160TenRoot"+m.donor+".sparse_root⟩\n\n";}
 s+="def charts : Fin "+N+" → Chart := !["+order.map((_,i)=>"chart"+i).join(", ")+"]\n\ntheorem all_honest (i : Fin "+N+") : Honest rootWeights (charts i) := by\n  fin_cases i\n"+order.map((_,i)=>"  · exact honest"+i).join("\n")+"\n\n";
 const rows=[],map=new Map();function index(v){const f=Array(10).fill(0);for(const[j,x]of plan.S.entries())f[x]=v[j];const id=f.join(",");if(!map.has(id)){map.set(id,rows.length);rows.push(f)}return map.get(id);}
 function inspect(t){if(t.c){index(t.c);return inspect(t.yes)+inspect(t.no);}return 1;}inspect(plan.tree);
 for(const [i,r]of rows.entries())s+="def cond"+i+" : Form := linear "+array(r)+"\n";files[chartModule+".lean"]=s+foot;build.push(chartModule);
 const leafCount=new WeakMap();function count(t){let z=t.c?count(t.yes)+count(t.no):1;leafCount.set(t,z);return z;}count(plan.tree);
 function table(t,path){let specs=[];const m=plan.matrices[t.donor+"/"+t.action];for(let k=0;k<10;k++){const dual=t.dual[k]??{denominator:"1",weights:[]};const pairs=dual.weights.filter(([i])=>i>=plan.S.length).map(([i,x])=>[path.length-1-(i-plan.S.length),x]);if(pairs.some(([i])=>i<0||i>=path.length))throw Error("bad path offset");
    for(let p=0;p<10;p++){const val=pairs.reduce((sum,[i,x])=>sum+BigInt(x)*BigInt(rows[path[i].id][p])*BigInt(path[i].neg?-1:1),0n);if(val>BigInt(dual.denominator)*BigInt(m.m[p][k]))throw Error("compiled integer coefficient bound");}
    specs.push("⟨"+dual.denominator+", ["+pairs.map(([j,x])=>"("+j+", "+x+")").join(", ")+"]⟩");}return ".leaf "+order.indexOf(t.donor+"/"+t.action)+" (fun k => ("+array(specs)+" : Array Dual)[k.val]!)";}
 function negative(i){return "(fun i => -(cond"+i+" i))";}function pathExpr(p){return "["+p.map(q=>q.neg?negative(q.id):"cond"+q.id).join(", ")+"]";}
 function term(t,path){if(!t.c)return table(t,path);const i=index(t.c);return ".split cond"+i+" ("+term(t.yes,[{id:i,neg:false},...path])+") ("+term(t.no,[{id:i,neg:true},...path])+")";}
 const chunks=[];function split(t,path){if(leafCount.get(t)<=maxLeaves){const i=chunks.length;chunks.push({t,path,i});return {i};}const cond=index(t.c);return{cond,yes:split(t.yes,[{id:cond,neg:false},...path]),no:split(t.no,[{id:cond,neg:true},...path])};}
 const top=split(plan.tree,[]),units=[];const perFile=15;for(let i=0;i<chunks.length;i+=perFile){let name=base+"Part"+Math.floor(i/perFile),part="import "+chartModule+"\n\n"+header;for(const ch of chunks.slice(i,i+perFile)){part+="def subtree"+ch.i+" : Cover "+N+" :=\n  "+term(ch.t,ch.path)+"\n\ntheorem checked"+ch.i+" : validate charts "+pathExpr(ch.path)+" subtree"+ch.i+" = true := by decide +kernel\n\n";}files[name+".lean"]=part+foot;units.push(name);build.push(name);}
 function root(t){return "i" in t?"subtree"+t.i:".split cond"+t.cond+" ("+root(t.yes)+") ("+root(t.no)+")";}
 function proof(t){return "i"in t?"checked"+t.i:"Bool.and_eq_true_iff.mpr ⟨"+proof(t.yes)+", "+proof(t.no)+"⟩";}
 const result="Root"+n;let final=units.map(x=>"import "+x).join("\n")+"\n\n"+header+"private def complete : Cover "+N+" :=\n  "+root(top)+"\n\nprivate theorem checked : validate charts [] complete = true :=\n  "+proof(top)+"\n\nend "+ns+"\n\nnamespace W160TenRoot"+n+"\n\n/-- Every weighting in the original ten-class simplex has a real sparse half. -/\ntheorem sparse_root : W160TenCover.Good "+ns+".rootWeights :=\n  W160TenCones.transport _ _ "+ns+".all_honest "+ns+".complete "+ns+".checked\n\nend W160TenRoot"+n+"\n";files[result+".lean"]=final;build.push(result);return {files,build,donors:imports,chunks:chunks.length,distinct_forms:rows.length};
}

const here=path.dirname(fileURLToPath(import.meta.url));
const [rootText,geometryPath,dest]=process.argv.slice(2);
if(!rootText||!geometryPath||!dest)throw Error("Usage: node emit.mjs ROOT PATH_TO_TEN NEW_OUTPUT_DIRECTORY");
const read=(base,name)=>JSON.parse(fs.readFileSync(path.join(base,name),"utf8"));
const inputs=[read(geometryPath,"polytope.json"),read(geometryPath,"triangulation.json"),read(geometryPath,"symmetry-cover.json")];
const packet=read(here,"root-"+rootText+".json"), independent=replay(packet,...inputs);
if(String(packet.root)!==rootText)throw Error("Certificate root mismatch");
const p=emitRoot(packet,...inputs),expect=read(here,"native-inputs.json")[rootText];
if(JSON.stringify(p.build)!==JSON.stringify(expect.order)||JSON.stringify(p.donors)!==JSON.stringify(expect.donors))throw Error("Module order or donor set diverged");
fs.mkdirSync(dest);
for(const [name,body] of Object.entries(p.files)){
  const data=Buffer.from(body,"utf8"), h=createHash("sha256").update(data).digest("hex");
  const gt=createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
  const pin=expect.sources[name];if(!pin||pin.sha256!==h||pin.git_blob!==gt||pin.bytes!==data.length)throw Error("Generated source mismatch "+name);
  fs.writeFileSync(path.join(dest,name),data);
}
console.log(JSON.stringify({root:packet.root,independent,modules:p.build,distinct_forms:p.distinct_forms,chunks:p.chunks}));
