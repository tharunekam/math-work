/** Localize each certificate to a genuine positive marked graph and its excluded ancestors. */
import { readFileSync, mkdirSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { join, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { clipBlocks, markedPattern, newLeaf } from "./marked_packet.mjs";

function graphTarget(path) {
  const stem = path.slice("proofs/".length, -".lean".length);
  const names = stem.split(".");
  const last = names.pop();
  return {stem, parent: "OMA.R_"+names.join("_"), last};
}

function graphPremises(distance) {
  return "∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),\n"+
    "    G.Connected → G.dist a b = "+distance+" → Fintype.card V ≤ 21 →\n"+
    "    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →\n"+
    "    G.degree a ≤ 2 → G.degree b ≤ 2 →\n"+
    "    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →\n";
}

function caseReduction(path, d, fullRoot, currentRoot, excluded, chosen, diagrams, stronger = null) {
  const {stem, parent, last} = graphTarget(path);
  const ns = "OMA.R_"+stem.replaceAll(".","_")+"_R1";
  const context = "V G a b conn distance cap floor ordinary atA atB near"+(stronger?" independent smaller":"");
  const negativeNames = excluded.map((_, i) => "absent"+i);
  const negative = excluded.map(id => "(¬ "+markedPattern(diagrams.get(id)).pred+")");
  const position = currentRoot === fullRoot ? [] : [markedPattern(diagrams.get(currentRoot)).pred];
  const child = markedPattern(diagrams.get(chosen)).pred;
  function proposition(name, conditions, description) {
    return "/-- "+description+" -/\ndef "+name+" : Prop :=\n  "+(stronger || graphPremises(d))+
      conditions.map(p=>"    "+p+" →\n").join("")+"    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G\n\n";
  }
  const header = "import "+parent.replace("OMA.","OMAReductions.")+"\n\nnamespace "+ns+"\n\nopen SimpleGraph\n\n";
  const present = proposition("H1", [...negative, child], "The specified marked subgraph occurs.");
  const absent = proposition("H2", [...negative, "(¬ "+child+")", ...position], "The specified marked subgraph is absent in the current case.");
  const inherited = position.length ? ["current"] : [];
  const params = ["V","_","G","_","a","b","conn","distance","cap","floor","ordinary","atA","atB","near",...(stronger?["independent","smaller"]:[]),...negativeNames,...inherited];
  const proof = "theorem main : H1 → H2 → "+parent+"."+last+" := by\n"+
    "  intro present absent "+params.join(" ")+"\n  by_cases found : "+child+"\n"+
    "  · exact present "+context+" "+[...negativeNames,"found"].join(" ")+"\n"+
    "  · exact absent "+context+" "+[...negativeNames,"found",...inherited].join(" ")+"\n\nend "+ns+"\n";
  return {text:header+present+absent+proof, path:"reductions/"+stem+".R1.lean", ns,
    children:["proofs/"+stem+".R1.H1.lean","proofs/"+stem+".R1.H2.lean"]};
}

function proveActiveIntervals(source, intervals) {
  const marker = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
  const start = source.indexOf(marker+"private theorem page0");
  const end = source.indexOf("private theorem allRows ", start);
  if (start<0 || end<start) throw Error("cannot locate the masked row pages");
  const lines = [];
  const spans = [];
  for (const [first,last] of intervals) {
    const names = [];
    for (let at=first; at<=last;) {
      const remaining = last-at+1;
      const count = remaining>=1024 ? 1024 : remaining>=128 ? 128 : Math.min(16,remaining);
      const name = "checkedSpan"+at;
      const proof = count===1024 ? "by apply eightPages <;> apply eightBlocks <;> decide +kernel" :
        count===128 ? "by apply eightBlocks <;> decide +kernel" : "by decide +kernel";
      lines.push(marker+"private theorem "+name+" : Segment "+at+" "+count+" :=\n  "+proof+"\n");
      names.push(name);
      at += count;
    }
    while (names.length>1) {
      const joined=[];
      for (let i=0;i<names.length;i+=2) joined.push(i+1===names.length?names[i]:"(append "+names[i]+" "+names[i+1]+")");
      names.splice(0,names.length,...joined);
    }
    spans.push(names[0]);
  }
  lines.push("private theorem in_checked_span {lo size i : ℕ} (span : Segment lo size)"+
    " (low : lo ≤ i) (high : i < lo+size) : Good i := by\n"+
    "  have result := span ⟨i-lo, by omega⟩\n  simpa only [show lo+(i-lo)=i by omega] using result\n");
  const disj = intervals.map(([lo,hi])=>lo===hi?"i = "+lo:lo===0?"i ≤ "+hi:"("+lo+" ≤ i ∧ i ≤ "+hi+")").join(" ∨ ");
  let combine = "private theorem activeRows (i : ℕ) (live : active i = true) : Good i := by\n"+
    "  have inside : "+disj+" := of_decide_eq_true live\n";
  if (intervals.length>1) combine += "  rcases inside with "+intervals.map(()=>"range").join(" | ")+"\n";
  for(let n=0;n<intervals.length;n++){
    const [lo,hi]=intervals[n];
    combine += (intervals.length===1?"  ":"  · ")+"exact in_checked_span (lo := "+lo+") (size := "+(hi-lo+1)+") "+
      spans[n]+" (by omega) (by omega)\n";
  }
  lines.push(combine);
  let out=source.slice(0,start)+lines.join("\n")+"\n"+source.slice(end);
  const before = /    have ok : Good i := by simpa using [^\n]+\n/;
  if (!before.test(out)) throw Error("conditional realization bridge not found");
  out=out.replace(before,"    have ok : Good i := activeRows i live\n");
  return out;
}

function emitDistance(source, sourcePath, plan, kernel, write, digest, growth=null) {
  const patterns = new Map(plan.diagrams.map(p=>[p.id,p]));
  const all = [...patterns.values()];
  let physical=0, diagrams=0;
  function visit(node, path, root, excluded){
    if (Object.hasOwn(node,"leaf")) {
      const leaf=plan.leaves[node.leaf], {parent,last}=graphTarget(path);
      if (leaf.root!==root || JSON.stringify(leaf.excluded)!==JSON.stringify(excluded)) throw Error("wrong enclosing case");
      const ids=leaf.intervals.flatMap(([lo,hi])=>Array.from({length:hi-lo+1},(_,i)=>lo+i));
      if(ids.length!==leaf.active || digest(ids.join("\n")+"\n")!==leaf.ids_sha256) throw Error("active states differ");
      const clipped=clipBlocks(source,leaf.intervals,excluded,plan.rows,digest);
      const group={ns:parent,module:parent.replace("OMA.","OMAReductions.")};
      const item={root,excluded_patterns:excluded};
      const leafSource=newLeaf(source,clipped.source,group,plan.distance,node.leaf,item,all,leaf.intervals,kernel,parent+"."+last,growth?.bridge);
      write(path,proveActiveIntervals(leafSource,leaf.intervals),{role:"marked graph proof",distance:plan.distance,
        root,removed:excluded,rows:leaf.active,closed_ids_sha256:leaf.ids_sha256,clipped:clipped.receipt});
      physical+=leaf.active;
      return;
    }
    if (!patterns.has(node.diagram)) throw Error("unknown graph diagram");
    const part=caseReduction(path,plan.distance,plan.root,root,excluded,node.diagram,patterns,growth?.premises);
    write(part.path,part.text,{role:"marked graph reduction",distance:plan.distance,root,excluded,child:node.diagram});
    diagrams++;
    visit(node.present, part.children[0], node.diagram, excluded);
    visit(node.absent, part.children[1], root, [...excluded,node.diagram]);
  }
  visit(plan.tree,sourcePath,plan.root,[]);
  if (physical!==plan.checked_occurrences || diagrams!==plan.splits.length) throw Error("incomplete tree traversal");
}

function exactDistanceFile(family, distance, path) {
  const {parent,last} = graphTarget(path);
  const first=family.indexOf("namespace Erdos64BoundedCycles.LocalDistance6\n");
  const label="Erdos64BoundedCycles.LocalDistance"+distance;
  const lo=family.indexOf("namespace "+label+"\n");
  const end="end "+label+"\n";
  const hi=family.indexOf(end,lo);
  if(first<0 || lo<first || hi<lo) throw Error("cannot extract exact distance "+distance);
  const sharedStart=family.indexOf("namespace W402.BitParallelReach\n");
  const coreStart=family.indexOf("namespace Erdos64BoundedCycles\n",sharedStart);
  const sharedEnd=family.indexOf("namespace W402\n",coreStart);
  const documentation=family.indexOf("/-! ");
  if (sharedStart<0||coreStart<sharedStart||sharedEnd<coreStart||documentation<0) throw Error("missing generic graph checker");
  const pre=distance===9 ? family.slice(0,first) :
    family.slice(0,documentation)+"/-! The finite certificate for a pair of marked vertices at distance "+distance+". -/\n\n"+
    family.slice(sharedStart,sharedEnd);
  const prefix=pre.replace(/^import OMAReductions\.[^\n]+/,"import "+parent.replace("OMA.","OMAReductions."));
  return prefix+family.slice(lo,hi+end.length)+"\ntheorem OMA.solution : "+parent+"."+last+" := by\n"+
    "  intro V _ G _ a b conn distance cap floor ordinary atA atB near\n"+
    "  exact "+label+".complete G conn distance cap floor ordinary atA atB near\n";
}

function splitFar(family,path) {
  const {stem,parent,last}=graphTarget(path), ns="OMA.R_"+stem.replaceAll(".","_")+"_R1";
  const paths=[1,2,3,4].map(i=>"proofs/"+stem+".R1.H"+i+".lean");
  let text="import "+parent.replace("OMA.","OMAReductions.")+"\n\nnamespace "+ns+"\n\nopen SimpleGraph\n\n";
  const ending="    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G\n\n";
  for(let i=0;i<4;i++){
    const d=i+6;
    const pre=graphPremises(d).replace("G.dist a b = 9","9 ≤ G.dist a b");
    text+="/-- The marked vertices are "+(i===3?"at distance at least nine":"at distance "+d)+". -/\n"+
      "def H"+(i+1)+" : Prop :=\n  "+pre+ending;
  }
  text+="theorem main : H1 → H2 → H3 → H4 → "+parent+"."+last+" := by\n"+
    "  intro six seven eight far V _ G _ a b conn lower cap floor ordinary atA atB near\n";
  for(const [j,n] of ["six","seven","eight"].entries())text+="  by_cases h"+n+" : G.dist a b = "+(j+6)+"\n"+
    "  · exact "+n+" V G a b conn h"+n+" cap floor ordinary atA atB near\n";
  text+="  exact far V G a b conn (by omega) cap floor ordinary atA atB near\n\nend "+ns+"\n";
  const ninth=exactDistanceFile(family,9,paths[3]);
  const at=ninth.indexOf("theorem OMA.solution :");
  const far=ninth.slice(0,at)+"theorem OMA.solution : "+ns+".H4 := by\n"+
    "  intro V _ G _ a b conn lower cap floor ordinary atA atB near\n"+
    "  by_cases beyond : 10 ≤ G.dist a b\n"+
    "  · exact W402.long_mark_distance G conn beyond cap floor ordinary\n"+
    "  exact Erdos64BoundedCycles.LocalDistance9.complete G conn (by omega) cap floor ordinary atA atB near\n";
  return {path:"reductions/"+stem+".R1.lean",text,paths,far};
}

function generate(worker,plans,output) {
  const read=path=>readFileSync(join(worker,path),"utf8");
  const digest=source=>createHash("sha256").update(source,"utf8").digest("hex");
  const manifest=JSON.parse(read("checker/verified-stock-packet.json"));
  const summaries=JSON.parse(readFileSync(join(plans,"summary.json"),"utf8"));
  const kernel=read("conditional/ConditionalRows.lean");
  const files=[],seen=new Set();
  const original=manifest.files.map(f=>{
    const source=read(f.source);
    if(digest(source)!==f.sha256 || Buffer.byteLength(source)!==f.bytes)throw Error("source changed "+f.path);
    return source;
  });
  function write(path,source,info){
    const bytes=Buffer.byteLength(source);
    if(seen.has(path)||bytes>512*1024)throw Error("duplicate or oversized "+path);
    if(/\b(?:sorry|admit|native_decide)\b/.test(source))throw Error("unapproved proof term in "+path);
    seen.add(path);const name=join(output,"files",path);
    mkdirSync(dirname(name),{recursive:true});writeFileSync(name,source,"utf8");
    files.push({path,sha256:digest(source),bytes,...info});
  }
  for(const j of [0,1])write(manifest.files[j].path,original[j],{role:"original reduction"});
  const far=splitFar(original[6],manifest.files[6].path);
  write(far.path,far.text,{role:"distance reduction"});
  for(let d=2;d<=8;d++){
    const input=readFileSync(join(plans,"distance-"+d+".json"),"utf8");
    const summary=summaries.find(k=>k.distance===d);
    if(!summary||digest(input)!==summary.plan_sha256)throw Error("wrong plan source");
    const plan=JSON.parse(input),path=d<=5?manifest.files[d].path:far.paths[d-6];
    const base=d<=5?original[d]:exactDistanceFile(original[6],d,path);
    if(plan.distance!==d||plan.rows!==summary.original||plan.maximum>plan.row_budget)throw Error("invalid finite region");
    if(plan.splits.length)emitDistance(base,path,plan,kernel,write,digest);
    else write(path,base,{role:"whole exact distance",distance:d,rows:plan.rows});
  }
  write(far.paths[3],far.far,{role:"distance at least nine",distance:9,rows:251});
  const total=summaries.reduce((n,s)=>n+s.original,0);
  if(total!==71134)throw Error("uncovered original theorem");
  const record={canonical:manifest.canonical,parent_path:manifest.parent_path,parent_blob:manifest.parent_blob,
    checked_paths:manifest.checked_paths,rows:total,maximum:Math.max(...summaries.map(s=>s.maximum)),files,summaries};
  writeFileSync(join(output,"manifest.json"),JSON.stringify(record,null,2)+"\n");
  const sourceHashes=files.map(f=>f.sha256+"  "+f.path+"\n").join("");
  const replay=JSON.parse(read("checker/marked-budget-exact.json"));
  if (sourceHashes!==read("checker/marked-budget-sha256.txt") || digest(sourceHashes)!==replay.source_hashes_sha256 ||
      JSON.stringify(summaries)!==JSON.stringify(replay.summaries) || files.length!==replay.files || record.maximum!==replay.max_rows)
    throw Error("generated packet differs from the independent dominator-tree and source replay");
  writeFileSync(join(output,"sha256.txt"),sourceHashes);
  const measured=files.filter(f=>f.role==="marked graph proof"&&f.distance===5).sort((a,b)=>b.rows-a.rows)[0];
  if(!measured)throw Error("missing genuinely split distance-five proof");
  writeFileSync(join(output,"pilot.txt"),measured.path+"\n");
  console.log("W402_BUDGET_PACKET "+JSON.stringify({files:files.length,rows:total,maximum:record.maximum,
    largest_source:Math.max(...files.map(f=>f.bytes)),pilot:measured.path,pilot_rows:measured.rows}));
}

export {caseReduction,emitDistance,graphTarget,proveActiveIntervals};

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  const args=process.argv.slice(2);
  if(args.length!==3)throw Error("usage: marked_budget_packet.mjs WORKER PLANS OUTPUT");
  generate(...args);
}
