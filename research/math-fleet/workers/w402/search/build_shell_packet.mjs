/** Rebuild both original far-distance proof files from the accepted graph tables. */
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {dirname, join} from "node:path";
import {parseInputs, classify, assemble, shareShort} from "./graph_declarations.mjs";
import {changePositions} from "./direct_positions.mjs";
import {restoreTables} from "./audit_packed_source.mjs";
import {materializeGrowth} from "./physical_growth_case.mjs";

function makeShellModule(source,d) {
  const ns="Erdos64BoundedCycles.ShellDistance"+d;
  let s=source.replace("import GrowthSearch","import MarkedShell").replaceAll("Erdos64BoundedCycles.GrowthDistance"+d,ns).replaceAll("growthGuard programs","shellGrowthGuard matrixProgram");
  const key="private def guard (i j k";
  if(s.split(key).length!==2)throw Error("guard error");
  s=s.replace(key,"private def matrixProgram : ℕ → ℕ → ℕ :=\n  W402.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)\n\n"+key);
  const i=s.indexOf("    (independent :",s.indexOf("theorem complete {")),j=s.indexOf(" : Dyadic G :=",i);
  if(i<=0||j<=i||!s.slice(i,j).includes("smaller : ∀"))throw Error("missing hypothesis range");
  s=s.slice(0,i).trimEnd()+s.slice(j);
  const before=s;
  s=s.replace(/growth_search_conclude \(total := (\d+)\) \(root := (\d+)\) G connected \(by decide\)\n    distance cap floor ordinary atA atB near independent smaller programs growthWord/, "shell_search_conclude (total := $1) (root := $2) G (connected a b) (by decide)\n    distance cap floor ordinary atA atB near matrixProgram growthWord");
  if(before===s||/\b(?:independent|smaller|growth_search_conclude)\b/.test(s))throw Error("extra graph hypotheses");
  return s;
}

function shellHeader(original,originalLong,cached,shell,parseInputs) {
  const scrub=s=>s.split("\n").filter(l=>!l.startsWith("import ")&&!l.startsWith("#print axioms ")).join("\n").trim();
  const ns=/^namespace ([\w.]+)\n([\s\S]*?)^end \1[ \t]*$/gm;
  const count=s=>[...s.matchAll(ns)].length;
  const originalParsed=parseInputs([original],count(original)), known=new Set(originalParsed.ds.map(x=>x.name));
  const end=originalLong.indexOf("\nend Erdos64BoundedCycles\n",originalLong.indexOf("theorem long_mark_distance"));
  if(end<0)throw Error("missing original long-distance proof");
  const prefix=originalLong.slice(0,end)+"\nend Erdos64BoundedCycles\n";
  const parsed=parseInputs([prefix+"\nnamespace Registration\nend Registration\n"],count(prefix)+1);
  const additions=[];
  for(const [group,b] of parsed.blocks.entries()) {
    const fresh=parsed.ds.filter(d=>d.group===group&&!known.has(d.name));
    if(fresh.length){
      additions.push(["namespace "+b[1],parsed.opens[group],...fresh.map(d=>d.src),"end "+b[1]].filter(Boolean).join("\n\n"));
      fresh.forEach(d=>known.add(d.name));
    }
  }
  const cut=original.lastIndexOf("\nnamespace OMA.R_");
  if(cut<0)throw Error("missing first reduction header");
  const cache=cached.split("\nnamespace Erdos64BoundedCycles")[0];
  return original.slice(0,cut)+"\n\n"+[cache,shell,...additions].map(scrub).join("\n\n")+"\n\n"+original.slice(cut+1);
}

function shellPublic(mods,d,root,meta,parent,parseInputs,classify,assemble,shareShort) {
  const clean=s=>s.split("\n").filter(l=>!l.startsWith("import ")&&!l.startsWith("#print axioms ")).join("\n").trim();
  const path=meta.files[d].path,m=path.slice(7,-5).split("."),last=m.pop(),key=m.join("_");
  const imports="import OMAReductions.R_"+key;
  let section=imports+"\n\n/-!\n# "+(d===5?"Distance five":"Distance at least six")+" between the marked vertices\n\nThe finite cases use the degree bounds at the marked vertices and their neighbors. Every certificate checks all admissible extensions of its named graph.\n-/\n\n"+mods.map(clean).join("\n\n")+"\n\n";
  if(d===5)section+="theorem OMA.solution : OMA.R_"+key+"."+last+" := by\n  intro V _ G _ a b conn distance cap floor ordinary atA atB near\n  exact Erdos64BoundedCycles.ShellDistance5.complete G conn distance cap floor ordinary atA atB near\n";
  else section+=`namespace Erdos64BoundedCycles

open SimpleGraph

theorem shell_far_complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (conn : G.Connected) (lower : 6 ≤ G.dist a b) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G := by
  by_cases far : 10 ≤ G.dist a b
  · exact long_mark_distance G conn far cap floor ordinary
  have possibilities : G.dist a b = 6 ∨ G.dist a b = 7 ∨ G.dist a b = 8 ∨ G.dist a b = 9 := by omega
  rcases possibilities with h | h | h | h
  · exact ShellDistance6.complete G conn h cap floor ordinary atA atB near
  · exact ShellDistance7.complete G conn h cap floor ordinary atA atB near
  · exact ShellDistance8.complete G conn h cap floor ordinary atA atB near
  · exact ShellDistance9.complete G conn h cap floor ordinary atA atB near

end Erdos64BoundedCycles

theorem OMA.solution : OMA.R_${key}.${last} := by
  intro V _ G _ a b conn lower cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.shell_far_complete G conn lower cap floor ordinary atA atB near
`;
  const ins=[root,"",section], groups=[...root.matchAll(/^namespace ([\w.]+)\n([\s\S]*?)^end \1[ \t]*$/gm)].length;
  const parsed=parseInputs(ins,groups),classes=classify(ins,parsed), leaf=classes.leaves[2];
  if(!leaf.has("Erdos64BoundedCycles.shell_search_conclude")||!leaf.has("W402.EdgeMinimal.shell_saturation_sound"))throw Error("shell soundness absent");
  if(d===6){for(const d of [10,11,12,13])if(!leaf.has("Erdos64BoundedCycles.Distance"+d+".complete"))throw Error("missing long distance "+d);}
  const out=assemble(ins,parsed,classes,true)[2].replaceAll("W402.","W402Short.").replace(/\bnamespace W402\b(?!Short)/g,"namespace W402Short").replace(/\bend W402\b(?!Short)/g,"end W402Short").replaceAll("Erdos64BoundedCycles","Erdos64ShortCycles");
  const compact=shareShort(out,parent), renamed=compact.source.replaceAll("W402Short","W402Shell").replaceAll("Erdos64ShortCycles","Erdos64ShellCycles");
  return {source:renamed,path,declarations:leaf.size,shared:compact.groups};
}

const [worker, destination] = process.argv.slice(2);
if (!worker || !destination) throw Error("expected worker and output directories");
const read = name => readFileSync(join(worker,name),"utf8");
const digest = value => createHash("sha256").update(value,"utf8").digest("hex");
const stock = JSON.parse(read("checker/paged-stock-packet.json"));
const expected = JSON.parse(read("checker/shell-stock-packet.json"));
const inputs = JSON.parse(read("checker/explicit-positions.json"));
const parent = read(stock.files[0].source);
const root = shellHeader(read("growth-packet/"+stock.files[0].path),
  read("subset-packet/"+stock.files[6].path),read("capacity-growth/CachedGrowth.lean"),
  read("marked-shell/MarkedShell.lean"),parseInputs);
const mods = new Map();
for(let d=5; d<=9; d++) {
  const source = read((d<=6?"accepted-distances/":"explicit/")+"ExplicitDistance"+d+".lean");
  if(digest(source)!==inputs.targets.find(t=>t.distance===d).sha256) throw Error("changed accepted source");
  const restored=restoreTables(source.replace("import ExplicitGraphCore","import PairedCore"),d)
    .source.replace("r.pivot r.neighborhoods r.matrix r.seen","r.pivot r.neighborhoods r.seen");
  const original=changePositions(restored,false).source;
  if(digest(original)!==inputs.numerical_sources.find(t=>t.distance===d).original_sha256) throw Error("changed original graph census");
  const result=materializeGrowth(original,source,d,3,4,21,true,0,true);
  const goal=expected.files.find(f=>f.distance===(d===5?5:6)).cases.find(t=>t.distance===d);
  for(const stat of ["rows","extensions","fuel","program_roots","database_rows","checked_nodes","kinds","witnesses"]) {
    if(JSON.stringify(result.evidence[stat])!==JSON.stringify(goal[stat])) throw Error("changed physical witness counts: "+d+" "+stat);
  }
  mods.set(d,makeShellModule(result.source,d));
}
for(const d of [5,6]) {
  const file=expected.files.find(f=>f.distance===d);
  const names=d===5?[5]:[6,7,8,9];
  const out=shellPublic(names.map(j=>mods.get(j)),d,root,stock,parent,parseInputs,classify,assemble,shareShort);
  if(out.path!==file.path || digest(out.source)!==file.sha256 || Buffer.byteLength(out.source)!==file.bytes || file.bytes>524288) throw Error("changed complete public proof "+d);
  const path=join(destination,file.path);
  mkdirSync(dirname(path),{recursive:true});
  writeFileSync(path,out.source,"utf8");
  console.log(JSON.stringify({distance:d,path:file.path,sha256:file.sha256,bytes:file.bytes,rows:file.rows,extensions:file.extensions}));
}
