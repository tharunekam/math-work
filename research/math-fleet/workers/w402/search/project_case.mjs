import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";

function numericLookup(name, values, width) {
  let packed = 0n;
  const bits = BigInt(width);
  for (let ix=values.length-1; ix>=0; ix--) packed = (packed << bits) | BigInt(values[ix]);
  for (let ix=0; ix<values.length; ix++) {
    if (Number((packed >> (bits*BigInt(ix))) & ((1n<<bits)-1n)) !== values[ix]) {
      throw Error("finite lookup failed its full inverse check");
    }
  }
  return "private def " + name + "Data : ℕ := 0x" + packed.toString(16) + "\n\n" +
    "private def " + name + " (i : ℕ) : ℕ :=\n  (" + name + "Data >>> (" + width + "*i)) &&& " +
    ((1n<<bits)-1n) + "\n\n";
}

function pairwiseJoin(names) {
  if (names.length===1) return names[0];
  const middle = Math.floor(names.length/2);
  return "(append " + pairwiseJoin(names.slice(0,middle)) + " " +
    pairwiseJoin(names.slice(middle)) + ")";
}

export function traceReferences(original, distance, count) {
  const edges = Array.from({length:count},()=>[]), orders = [];
  const result = auditSubset(original,distance,{
    sharedLayers:true,
    onReference(i,child,size) { edges[i].push([child,size]); },
    onState(i,n) { orders[i]=n; },
  });
  if (result.rows!==count || result.root!==count-1) throw Error("unexpected rooted graph count");
  return {edges,orders,root:result.root};
}

export function project(explicit, distance, cap, trace) {
  const {edges,orders,root} = trace;
  const reached = new Set([root]);
  for (let i=root; i>=0; i--) if (reached.has(i)) {
    if (orders[i]>cap) throw Error("reached a row beyond the graph cap");
    for (const [child,size] of edges[i]) if (size<=cap) reached.add(child);
  }
  const active=[...reached].sort((a,b)=>a-b);
  const inverse=Array(orders.length).fill(0);
  active.forEach((i,p)=>{ inverse[i]=p; });
  let childEdges=0;
  for (const [p,i] of active.entries()) {
    if (inverse[i]!==p) throw Error("row relocation failed");
    for(const [child,size] of edges[i]) if (size<=cap) {
      if (!reached.has(child) || inverse[child]>=p || active[inverse[child]]!==child) {
        throw Error("projected reference is missing or forward");
      }
      childEdges++;
    }
  }
  const originalIndex = numericLookup("originalIndex",active,Math.max(1,Math.ceil(Math.log2(orders.length))));
  const targetIndex = numericLookup("targetIndex",inverse,Math.max(1,Math.ceil(Math.log2(active.length))));
  function replaceOnce(text, before, after) {
    if (text.split(before).length!==2) throw Error("ambiguous source fragment: " + before.slice(0,60));
    return text.replace(before,after);
  }
  const marker = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
  const start=explicit.indexOf(marker+"private theorem page0");
  const end=explicit.indexOf(marker+"theorem complete");
  if (start<0 || end<=start) throw Error("page boundaries are missing");
  let prefix=explicit.slice(0,start), tail=explicit.slice(end);
  const field="private def fields (i : ℕ) : DecodedGraph :=\n";
  prefix=replaceOnce(prefix,field,originalIndex+targetIndex+
    "private def remap : Outcome → Outcome\n" +
    "  | .previous child => .previous (targetIndex child)\n" +
    "  | .copy child labels => .copy (targetIndex child) labels\n" +
    "  | .ring a b path => .ring a b path\n\n" +field+"  let i := originalIndex i\n");
  const decoder=distance===4?"sharedAutomaticActions":"sharedRanklessActions";
  const old=decoder+" i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual";
  prefix=replaceOnce(prefix,old,"("+old.replace(decoder+" i",decoder+" (originalIndex i)").replace("< 21","< "+cap)+
    ").map (fun entry => (remap entry.1, entry.2))");
  prefix=replaceOnce(prefix,"pairedRow db mask "+distance+" 21 i","pairedRow db mask "+distance+" "+cap+" i");
  const total=active.length, pieces=[], names=[];
  for(let at=0;at<total;) {
    const left = total-at, length=left>=1024?1024:left>=128?128:left;
    const name="page"+names.length;
    const tactics = length===1024?"apply eightPages <;> apply eightBlocks <;> decide +kernel":
      length===128?"apply eightBlocks <;> decide +kernel":"decide +kernel";
    pieces.push(marker+"private theorem "+name+" : Segment "+at+" "+length+" :=\n  by "+tactics);
    names.push(name);at+=length;
  }
  pieces.push("private theorem allRows (i : Fin "+total+") : guardedRowValid db guard "+cap+" i = true := by\n" +
    "  apply maskedRow_sound db mask witness encoded "+distance+" "+cap+" i\n" +
    "  apply pairedRow_sound db mask witness "+distance+" "+cap+" i (rowActions i) rfl (fun _ => rfl)\n" +
    "  simpa using "+pairwiseJoin(names)+" i");
  tail=replaceOnce(tail,"(cap : Fintype.card V ≤ 21)","(cap : Fintype.card V ≤ "+cap+")");
  tail=replaceOnce(tail,"(total := "+orders.length+") (root := "+root+")",
    "(total := "+total+") (root := "+(total-1)+")");
  const ns="Erdos64BoundedCycles.LocalDistance"+distance;
  const projected=(prefix+pieces.join("\n\n")+"\n\n"+tail).replaceAll(ns,
    "Erdos64BoundedCycles.Order"+cap+"Distance"+distance);
  return {source:projected,rows:total,references:childEdges};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , originalPath, explicitPath, manifestPath, dText, cText, destination]=process.argv;
  const d=Number(dText),cap=Number(cText);
  if (!Number.isInteger(d) || d<2 || d>9 || !Number.isInteger(cap) || cap<14 || cap>21) {
    throw Error("invalid distance or order cap");
  }
  const digest=s=>createHash("sha256").update(s).digest("hex");
  const original=readFileSync(originalPath,"utf8"), explicit=readFileSync(explicitPath,"utf8");
  const manifest=JSON.parse(readFileSync(manifestPath,"utf8"));
  const numerical=manifest.numerical_sources.find(x=>x.distance===d),target=manifest.targets.find(x=>x.distance===d);
  if (digest(original)!==numerical.original_sha256 || digest(explicit)!==target.sha256) throw Error("original source pin mismatch");
  const projection=project(explicit,d,cap,traceReferences(original,d,target.rows));
  writeFileSync(destination,projection.source,"utf8");
  console.log(JSON.stringify({distance:d,cap,rows:projection.rows,references:projection.references,
    source_sha256:digest(projection.source),original_sha256:target.sha256}));
}
