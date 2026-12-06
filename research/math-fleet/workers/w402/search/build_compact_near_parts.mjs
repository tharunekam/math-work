/** Build the three geometric partitions after quota-preserving edge minimization. */
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {dirname, join} from "node:path";
import {newLeaf, markedPattern} from "./marked_packet.mjs";
import {caseReduction, proveActiveIntervals, graphTarget} from "./marked_budget_packet.mjs";

function directTree(distance,source,path,plan,conditional,bridge,api,hash) {
  if(plan.distance!==distance||![2,3,4].includes(distance))throw Error("invalid short-distance plan");
  const strong="∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),\n"+
    "    G.Reachable a b → G.dist a b = "+distance+" → Fintype.card V ≤ 21 →\n"+
    "    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →\n"+
    "    G.degree a ≤ 2 → G.degree b ≤ 2 →\n"+
    "    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →\n"+
    "    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →\n";
  const diagrams=new Map(plan.patterns.map(p=>[p.id,p]));
  const marker="namespace Erdos64ShortCycles.DirectDistance"+distance+"\n";
  const first=source.indexOf(marker);
  if(first<0)throw Error("missing concrete row data");
  const generic=source.slice(0,first)+[conditional,bridge].map(s=>
    s.slice(s.indexOf("namespace Erdos64BoundedCycles"),s.indexOf("#print axioms"))
      .replaceAll("Erdos64BoundedCycles","Erdos64ShortCycles").trim()+"\n\n").join("");
  const all=[];
  function emit(path,text,meta){
    text=text.replaceAll("Erdos64ShortCycles","Erdos64Near"+distance).replaceAll("W402Short","Erdos64NearSearch"+distance);
    const bytes=Buffer.byteLength(text, "utf8");
    if(bytes>524288||/\b(?:sorry|admit|native_decide)\b/.test(text)||all.some(p=>p.path===path))
      throw Error("invalid direct marked file "+path);
    all.push({distance,path,bytes,sha256:hash(text),...meta,source:text});
  }
  function visit(node,target,current,absent,top) {
    if(Object.hasOwn(node,"leaf")){
      const part=plan.cases[node.leaf],targetNames=api.graphTarget(target);
      if(part.root!==current||JSON.stringify(part.excluded)!==JSON.stringify(absent))throw Error("case predicates differ");
      const scope={ns:targetNames.parent,module:targetNames.parent.replace("OMA.","OMAReductions.")};
      const leaf=api.newLeaf(source,source,scope,distance,node.leaf,{root:current,excluded_patterns:absent},plan.patterns,
        part.intervals,conditional,targetNames.parent+"."+targetNames.last,bridge);
      const result=api.proveActiveIntervals(leaf,part.intervals);
      if(!result.includes("apply direct_search_from_marked_row")||result.includes("original_short_case")||
         !result.includes("near independent matrixProgram"))throw Error("direct case proof interface differs");
      emit(target,result,{kind:"proof",rows:part.rows,extensions:part.extensions});
      return;
    }
    const reduced=api.caseReduction(target,distance,plan.root,current,absent,node.diagram,diagrams,strong);
    let text=reduced.text.replaceAll("near independent smaller","near independent");
    if(top){
      const names=api.graphTarget(target),pred=api.markedPattern(diagrams.get(node.diagram)).pred.replaceAll("G.Adj","K.Adj");
      const main="theorem main : H1 → H2 → "+names.parent+"."+names.last+" := by\n"+
        "  intro present absent V _ G _ a b connected distance cap floor ordinary atA atB near\n"+
        "  apply Erdos64ShortCycles.original_short_case G connected distance (by decide) floor ordinary atA atB near\n"+
        "  intro K _ reachable same floorK ordinaryK atAK atBK nearK independent\n"+
        "  by_cases found : "+pred+"\n"+
        "  · exact present V K a b reachable same cap floorK ordinaryK atAK atBK nearK independent found\n"+
        "  · exact absent V K a b reachable same cap floorK ordinaryK atAK atBK nearK independent found\n\nend "+reduced.ns+"\n";
      text=generic+text.slice(text.indexOf("namespace "+reduced.ns),text.indexOf("theorem main :"))+main;
    }
    if(text.includes("near independent smaller"))throw Error("invalid induction premise in direct case");
    emit(reduced.path,text,{kind:"reduction",diagram:node.diagram});
    visit(node.present,reduced.children[0],node.diagram,absent,false);
    visit(node.absent,reduced.children[1],current,[...absent,node.diagram],false);
  }
  visit(plan.tree,path,plan.root,[],true);
  return all;
}

const [worker, out] = process.argv.slice(2);
if (!worker || !out) throw Error("usage: build_compact_near_parts.mjs WORKER OUTPUT");
const read = path => readFileSync(join(worker, path), "utf8");
const hash = source => createHash("sha256").update(source, "utf8").digest("hex");
const rows = JSON.parse(read("publication/all-distances.json")).rows;
const plans = JSON.parse(read("checker/compact-marked-partitions.json"));
const expected = JSON.parse(read("checker/near-geometric-files.json"));
const emitted = [];
for (const d of [2,3,4]) {
  const record = rows[d+1], raw = read(record.source);
  if (hash(raw)!==record.sha256 || record.blob!==plans[d].blob) throw Error("original graph case changed");
  const files = directTree(d, raw, record.path, plans[d], read("conditional/ConditionalRows.lean"),
    read("conditional/DirectMarkedRows.lean"), {newLeaf, markedPattern, caseReduction, proveActiveIntervals, graphTarget}, hash);
  for(const {source, ...meta} of files) {
    const destination=join(out, meta.path);
    mkdirSync(dirname(destination), {recursive:true});
    writeFileSync(destination,source,"utf8");
    emitted.push(meta);
  }
}
if(JSON.stringify(emitted)!==JSON.stringify(expected.files))throw Error("regenerated marked proofs differ from recorded sources");
console.log(JSON.stringify({verifiedFiles:emitted.length, leaves:emitted.filter(x=>x.kind==="proof").length,
  largestLeaf:Math.max(...emitted.map(x=>x.rows||0)), largestBytes:Math.max(...emitted.map(x=>x.bytes))}));
