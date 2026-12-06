/** Rebuild the three exact public hypotheses from the independently reversible source tables. */
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {dirname, join} from "node:path";
import {parseInputs, classify, assemble} from "./graph_declarations.mjs";
import {changePositions} from "./direct_positions.mjs";
import {restoreTables} from "./audit_packed_source.mjs";
import {materializeGrowth} from "./physical_growth_case.mjs";

function makeShortModule(source,d) {
const ns="Erdos64BoundedCycles.DirectDistance"+d;
let text=source.replace("import GrowthSearch","import ShortReduction")
  .replaceAll("Erdos64BoundedCycles.GrowthDistance"+d,ns)
  .replaceAll("growthGuard programs","directMatrixGrowthGuard matrixProgram");
const anchor="private def guard (i j k";
if(text.split(anchor).length!==2)throw Error("one guard expected");
text=text.replace(anchor,`private def matrixProgram : ℕ → ℕ → ℕ :=
  W402.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

`+anchor);
const from=text.indexOf("    (independent :",text.indexOf("theorem complete {V : Type}"));
const to=text.indexOf(" : Dyadic G :=",from);
if(from<0||to<from||!text.slice(from,to).includes("smaller : ∀"))throw Error("checked source conclusion changed");
text=text.slice(0,from)+text.slice(to);
const block=text.match(/  growth_search_conclude \(total := (\d+)\) \(root := (\d+)\) G connected \(by decide\)\n    distance cap floor ordinary atA atB near independent smaller programs growthWord (\d+) db witness (\[[0-9,]+\])\n    \(by decide\) \(by decide \+kernel\) allRows/);
if(!block)throw Error("checked source lost its final exact application");
text=text.replace(block[0],`by
  apply original_short_case G connected distance (by decide) floor ordinary atA atB near
  intro K _ reachable same floorK ordinaryK atAK atBK nearK independent
  exact direct_matrix_growth_search_conclude (total := ${block[1]}) (root := ${block[2]}) K reachable (by decide)
    same cap floorK ordinaryK atAK atBK nearK independent matrixProgram growthWord ${block[3]} db witness ${block[4]}
    (by decide) (by decide +kernel) allRows`);
if(text.includes(" smaller")||text.includes("growthGuard programs"))throw Error("unavailable hypothesis");
return text.replace(")\n : Dyadic G :=\nby",") : Dyadic G := by");
}

function renderPublicShort(mod, d, root, manifest){
const clean=mod.split("\n").filter(l=>!l.startsWith("import ")&&!l.startsWith("#print axioms ")).join("\n").trim();
const path=manifest.files[d].path,m=path.slice(7,-5).split("."),last=m.pop(),parent=m.join("_");
const section="import OMAReductions.R_"+parent+"\n\n/-!\n# Distance "+d+" between two marked vertices\n\nQuota-preserving edge minimization keeps the exact marked distance. A finite growth certificate rules out every resulting graph without a dyadic cycle.\n-/\n\n"+clean+"\n\ntheorem OMA.solution : OMA.R_"+parent+"."+last+" := by\n  intro V _ G _ a b connected distance cap floor ordinary atA atB near\n  exact Erdos64BoundedCycles.DirectDistance"+d+".complete G connected distance cap floor ordinary atA atB near\n";
const inputs=[root,"",section], parsed=parseInputs(inputs,47), classes=classify(inputs,parsed);
const computed=assemble(inputs,parsed,classes,true)[2].replaceAll("W402.","W402Short.").replace(/\bnamespace W402\b(?!Short)/g,"namespace W402Short").replace(/\bend W402\b(?!Short)/g,"end W402Short").replaceAll("Erdos64BoundedCycles","Erdos64ShortCycles");return{source:computed,declarations:classes.leaves[2].size,bytes:Buffer.byteLength(computed),path};
}

function shareShort(source, parent){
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

const [worker, destination] = process.argv.slice(2);
if (!worker || !destination) throw Error("expected worker and output directories");
const read = path => readFileSync(join(worker,path),"utf8");
const digest = text => createHash("sha256").update(text,"utf8").digest("hex");
const stock = JSON.parse(read("checker/paged-stock-packet.json"));
const inputs = JSON.parse(read("checker/explicit-positions.json"));
const registration = JSON.parse(read("checker/short-stock-packet.json"));
const parent = read(stock.files[0].source);
if (digest(parent) !== registration.prerequisite.sha256) throw Error("changed canonical parent");
const originalHeader = read("growth-packet/"+stock.files[0].path);
const helpers = [
  read("capacity-growth/CachedGrowth.lean").split("\nnamespace Erdos64BoundedCycles")[0],
  read("edge-minimal/ShortQuota.lean"), read("short-distance/DirectGrowth.lean"), read("short-distance/ShortReduction.lean")
];
const scrub = source => source.split("\n").filter(line => !line.startsWith("import ") && !line.startsWith("#print axioms ")).join("\n").trim();
const split = originalHeader.lastIndexOf("\nnamespace OMA.R_");
if (split < 0) throw Error("missing original mathematical reduction");
const root = originalHeader.slice(0,split)+"\n\n"+helpers.map(scrub).join("\n\n")+"\n\n"+originalHeader.slice(split+1);
const rows = [];
for (const d of [2,3,4]) {
  const explicit = read("accepted-distances/ExplicitDistance"+d+".lean");
  if (digest(explicit) !== inputs.targets.find(row => row.distance === d).sha256) throw Error("changed accepted graph table");
  const imported = explicit.replace("import ExplicitGraphCore","import "+(d===4?"PairedCore4":"PairedCore"));
  const restored = restoreTables(imported,d).source.replace("r.pivot r.neighborhoods r.matrix r.seen","r.pivot r.neighborhoods r.seen");
  const original = changePositions(restored,false).source;
  if (digest(original) !== inputs.numerical_sources.find(row => row.distance === d).original_sha256) throw Error("original graph inverse failed");
  const rebuilt = materializeGrowth(original,explicit,d,3,4,21,true,0);
  if (rebuilt.evidence.checked_nodes[1] || rebuilt.evidence.kinds[1]) throw Error("smaller graph instruction present");
  const module = makeShortModule(rebuilt.source,d);
  const initial = renderPublicShort(module,d,root,stock);
  const compact = shareShort(initial.source,parent);
  const expected = registration.files.find(file => file.distance === d);
  if (digest(compact.source)!==expected.sha256 || compact.bytes!==expected.bytes || compact.bytes>512*1024 ||
      rebuilt.evidence.rows!==expected.rows || rebuilt.evidence.extensions!==expected.extensions) {
    throw Error("public Lean file or geometric footprint changed at distance "+d);
  }
  const output = join(destination,initial.path);
  mkdirSync(dirname(output),{recursive:true});
  writeFileSync(output,compact.source,"utf8");
  rows.push({distance:d, path:initial.path, sha256:expected.sha256, bytes:compact.bytes,
    graph:rebuilt.evidence, shared_declarations:compact.groups});
}
console.log(JSON.stringify(rows,null,2));
