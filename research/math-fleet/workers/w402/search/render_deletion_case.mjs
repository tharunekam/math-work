import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";
import { findDeletion } from "./audit_vertex_deletions.mjs";
import { project } from "./project_case.mjs";

function popcount(mask) {
  let count = 0;
  for (let m=mask; m; m&=m-1) count++;
  return count;
}

/** Record a sound guard only when it supersedes an original decreasing reference. */
export function traceDeletion(original, distance) {
  const orders=[], edges=[], advice=[], branches=[];
  let neighbor=-1, current=-1;
  const audit = auditSubset(original,distance,{
    sharedLayers:true,
    onState(i,n) { orders[i]=n; },
    onExtension(i,host,j) {
      neighbor=j; current=i; branches[i]=(branches[i]??0)+1;
    },
    onReference(i,child,n,host) {
      if (i!==current || neighbor<0 || neighbor>=n || host.length!==n) throw Error("extension order changed");
      const cut=findDeletion(host,5);
      const references=edges[i]??=[];
      if (!cut) { references.push([child,n]); return; }
      const degree=host.map(popcount);
      let tag, data;
      if (cut.kind==="high") {
        let x=-1,y=-1;
        for(let u=0;u<n&&x<0;u++) for(let v=u+1;v<n;v++) {
          if(degree[u]>=4&&degree[v]>=4&&((host[u]>>>v)&1)) { x=u;y=v;break; }
        }
        if (x<0) throw Error("missing adjacent vertices of degree at least four");
        tag=1;data=x+32*y;
      } else if (cut.kind.startsWith("delete")) {
        tag=2+cut.mask;data=0;
        if (!cut.mask || cut.mask >= (1<<n)-1) throw Error("improper deletion");
        for(let v=0;v<n;v++) {
          if ((cut.mask>>>v)&1) continue;
          const lower=Math.max(v<2?2:3,degree[v])-popcount(host[v]&cut.mask);
          if(lower<2)throw Error("residual degree below two");
          if(lower===2)data |= 1<<v;
        }
        if(popcount(data)>2)throw Error("excess residual marks");
      } else throw Error("an original child used an overfull vertex");
      const choices=advice[i]??=[];
      if(choices.some(row=>row[0]===neighbor))throw Error("repeated local guard");
      choices.push([neighbor,tag,data]);
    }
  });
  const root=audit.root;
  for(let i=0;i<=root;i++)edges[i]??=[];
  const active=new Set([root]);
  for(let i=root;i>=0;i--)if(active.has(i))for(const [child] of edges[i])active.add(child);
  const rows=[...active].sort((a,b)=>a-b), masks=[],starts=[],words=[];
  const kinds={high:0,deletion:0};
  for(const i of rows) {
    starts.push(words.length);
    let mask=0;
    for(const [neighbor,tag,data] of (advice[i]??[]).sort((a,b)=>a[0]-b[0])) {
      if(tag>=2**22 || data>=2**21 || neighbor>21)throw Error("guard field out of range");
      mask|=1<<neighbor;words.push(tag+2**22*data);
      kinds[tag===1?"high":"deletion"]++;
    }
    masks.push(mask);
  }
  for(const [index,i] of rows.entries())for(let j=0;j<=21;j++){
    const entry=(advice[i]??[]).find(x=>x[0]===j);
    if(Boolean((masks[index]>>>j)&1)!==Boolean(entry))throw Error("guard membership mismatch");
    if(entry) {
      const word=words[starts[index]+popcount(masks[index]&((1<<j)-1))];
      if(word%2**22!==entry[1]||Math.floor(word/2**22)!==entry[2])throw Error("guard code mismatch");
    }
  }
  return {edges,orders,root,rows,masks,starts,words,kinds,
    extensions:rows.reduce((sum,i)=>sum+branches[i],0)};
}

function table(name, values, width) {
  const max=2**width;
  if(values.some(v=>!Number.isSafeInteger(v)||v<0||v>=max))throw Error("lookup width too small");
  let encoded=0n;
  for(let i=values.length-1;i>=0;i--)encoded=(encoded<<BigInt(width))+BigInt(values[i]);
  for(let i=0;i<values.length;i++) {
    if(Number((encoded>>BigInt(width*i))&BigInt(max-1))!==values[i])throw Error("packed guard failed inverse");
  }
  return "private def "+name+"Data : ℕ := 0x"+encoded.toString(16)+"\n\nprivate def "+name+" (i : ℕ) : ℕ :=\n"+
    "  ("+name+"Data >>> ("+width+"*i)) &&& "+String(max-1)+"\n\n";
}

export function renderDeletion(explicit, distance, trace) {
  const cap=trace.bound??21;
  const candidate=project(explicit,distance,cap,trace);
  if(candidate.rows!==trace.rows.length)throw Error("projection disagrees with independent graph traversal");
  const advice=table("guardMask",trace.masks,22)+table("guardStart",trace.starts,Math.max(1,Math.ceil(Math.log2(trace.words.length+1))))+
    table("guardWord",trace.words,43)+
    "private def before : ℕ → ℕ → ℕ\n"+
    "  | _,0 => 0\n"+
    "  | m,k+1 => before m k + (if m.testBit k then 1 else 0)\n\n"+
    "private def cuts (i j : ℕ) : ℕ × ℕ :=\n"+
    "  let mask := guardMask i\n"+
    "  if mask.testBit j then\n"+
    "    let word := guardWord (guardStart i + before mask j)\n"+
    "    (word % 4194304,word / 4194304)\n"+
    "  else (0,0)\n\n";
  function once(s,a,b) {
    if (s.split(a).length!==2)throw Error("unexpected Lean source for "+a);
    return s.replace(a,b);
  }
  let s=candidate.source;
  s=once(s,"import ExplicitGraphCore","import DeletionSearch");
  s=s.replaceAll("Order"+cap+"Distance"+distance,"DeletionDistance"+distance);
  s=once(s,"private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK",
    advice+"private def guard (i j k : ℕ) (E : EdgeList) : Bool := deletionGuard cuts i j k E || localOK");
  s=once(s,"pairedRow db mask ","enhancedPairedRow (deletionGuard cuts) db mask ");
  s=once(s,"apply maskedRow_sound db mask ","apply enhancedMaskedRow_sound (deletionGuard cuts) db mask ");
  s=once(s,"apply pairedRow_sound db mask ","apply enhancedPairedRow_sound (deletionGuard cuts) db mask ");
  s=once(s,"theorem complete {V : Type*}","theorem complete {V : Type}");
  s=once(s,"G.degree c = 3) : Dyadic G :=","G.degree c = 3)\n    "+"(independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)\n    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),\n      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →\n      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)"+" : Dyadic G :=");
  s=once(s,"local_search_conclude (total", "deletion_search_conclude (total");
  s=once(s,"atA atB near db witness", "atA atB near independent smaller cuts db witness");
  return {source:s,meta:{distance,rows:trace.rows.length,original_rows:trace.orders.length,
    extensions:trace.extensions,retained_references:candidate.references,guards:trace.kinds}};
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , originalPath, explicitPath, manifestPath, distanceArg, target]=process.argv;
  const d=Number(distanceArg);
  if (!Number.isInteger(d) || d<2 || d>9 || !target) throw Error("expected original, explicit, manifest, distance and output");
  const bytes=path=>readFileSync(path,"utf8");
  const meta=JSON.parse(bytes(manifestPath));
  const original=bytes(originalPath),explicit=bytes(explicitPath);
  const digest=s=>createHash("sha256").update(s,"utf8").digest("hex");
  if(digest(original)!==meta.numerical_sources.find(m=>m.distance===d).original_sha256 ||
      digest(explicit)!==meta.targets.find(m=>m.distance===d).sha256)throw Error("source provenance mismatch");
  const result=renderDeletion(explicit,d,traceDeletion(original,d));
  writeFileSync(target,result.source,"utf8");
  console.log(JSON.stringify({...result.meta,sha256:digest(result.source)}));
}
