/** Emit the nine clipped geometric leaves and four corresponding canonical reductions. */
import {readFileSync, mkdirSync, writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {join, dirname} from "node:path";
import {fileURLToPath} from "node:url";

function clipBlocks(source, intervals, terminals, total, digest) {
  const value = name => {
    const match = source.match(new RegExp("^private def "+name+" : ℕ := (0x[0-9a-f]+)$","m"));
    if (!match) throw Error("missing table "+name);
    return BigInt(match[1]);
  };
  const desc = value("blockSizes"), offsets = value("blockOffsets"), payload = value("blockData");
  const rowDecoder = source.slice(source.indexOf("private def rowBlock "),source.indexOf("\n\n", source.indexOf("private def rowBlock ")));
  const sw = Number(rowDecoder.match(/blockSizes >>> \((\d+)\*i\)/)[1]);
  const ow = Number(rowDecoder.match(/blockOffsets >>> \((\d+)\*i\)/)[1]);
  const width = n => Math.max(1,n.toString(2).length);
  const bits = (v,start,n) => (v >> BigInt(start)) & ((1n << BigInt(n)) - 1n);
  const needed = new Set();
  for (const [lo,hi] of intervals) for(let i=lo>>4;i<=hi>>4;i++) needed.add(i);
  for (const i of terminals) needed.add(i>>4);
  const chosen = [...needed].sort((a,b)=>a-b), runs=[];
  for (const k of chosen) {
    if (!runs.length || runs.at(-1)[1]+1!==k) runs.push([k,k]);
    else runs.at(-1)[1]=k;
  }
  const blocks = chosen.map(k => {
    const lo = Number(bits(offsets,ow*k,ow)), hi=Number(bits(offsets,ow*(k+1),ow));
    if (hi<=lo) throw Error("reversed source interval");
    return [bits(desc,sw*k,sw),bits(payload,lo,hi-lo),hi-lo];
  });
  const joinedStarts=[0], packedBlocks=[]; let bitCount=0;
  for(const [,word,n] of blocks) {packedBlocks.push([word,n]);bitCount+=n;joinedStarts.push(bitCount);}
  const localWidth=width(BigInt(bitCount));
  const pack = parts => parts.reduceRight((acc,[v,k])=>(acc<<BigInt(k))|BigInt(v),0n);
  const d=pack(blocks.map(b=>[b[0],sw])), p=pack(packedBlocks), o=pack(joinedStarts.map(j=>[j,localWidth]));
  const lit=n=>"0x"+n.toString(16);
  const mapping=[]; let start=0;
  for(const [lo,hi] of runs) {mapping.push([lo,hi,start]);start+=hi-lo+1;}
  const rank = k => {for (const [lo,hi,start] of mapping) if (lo<=k && k<=hi) return start+k-lo; throw Error("missing input block");};
  const leanMap = mapping.map(([lo,hi,start]) => "  if "+lo+" ≤ i ∧ i ≤ "+hi+" then "+start+" + (i-"+lo+") else\n").join("")+"  0";
  const tables="private def blockSizes : ℕ := "+lit(d)+"\n\nprivate def blockOffsets : ℕ := "+lit(o)+"\n\nprivate def blockData : ℕ := "+lit(p)+"\n\n"+
    "private def blockRank (i : ℕ) : ℕ :=\n"+leanMap+"\n\n"+
    "private def rowBlock (i : ℕ) : ℕ × ℕ :=\n  let slot := blockRank i\n"+
    "  let first := (blockOffsets >>> ("+localWidth+"*slot)) % "+lit(1n<<BigInt(localWidth))+"\n"+
    "  let next := (blockOffsets >>> ("+localWidth+"*(slot+1))) % "+lit(1n<<BigInt(localWidth))+"\n"+
    "  ((blockSizes >>> ("+sw+"*slot)) % "+lit(1n<<BigInt(sw))+",\n    (blockData >>> first) % (2^(next-first)))";
  const first=source.indexOf("private def blockSizes : ℕ"), old=source.indexOf(rowDecoder);
  if(first<0 || old<=first) throw Error("decoder not found");
  const out=source.slice(0,first)+tables+source.slice(old+rowDecoder.length);
  const transcript=[];
  for(const k of chosen){
    const target=rank(k),oldLo=Number(bits(offsets,k*ow,ow)),oldHi=Number(bits(offsets,(k+1)*ow,ow));
    const lo=Number(bits(o,target*localWidth,localWidth)),hi=Number(bits(o,(target+1)*localWidth,localWidth));
    const a=bits(d,target*sw,sw),b=bits(p,lo,hi-lo);
    if(a!==bits(desc,k*sw,sw)||hi-lo!==oldHi-oldLo||b!==bits(payload,oldLo,oldHi-oldLo))throw Error("block relocation changed");
    transcript.push(k+" "+a.toString(16)+" "+b.toString(16));
  }
  const wholeRows=intervals.reduce((n,[a,b])=>n+b-a+1,0);
  return {source:out, receipt:{active:wholeRows,terminals,intervals,block_intervals:runs,
    count:chosen.length,original_count:Math.ceil(total/16),payload_bits:bitCount,
    original_payload_bits:width(payload),addressed_blocks_sha256:digest(transcript.join("\n")+"\n")}};
}

function markedPattern(pattern, n = "V") {
  const edges = [...pattern.edges].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  if (edges.some(([u,v])=>u<=v||u>=pattern.order||v<0)) throw Error("incorrect edge numbering");
  const literal = "([" + edges.map(([u,v])=>"("+u+","+v+")").join(",") + "] : List (ℕ × ℕ))";
  const pred = "(∃ xs : List "+n+", xs.length = "+pattern.order+" ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ "+
     "∀ e ∈ "+literal+", G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))";
  return {edges,literal,pred};
}

function newReduction(canonicalPath, originalDistance, patterns) {
  const p = canonicalPath.slice("proofs/".length,-".lean".length);
  const parts = p.split("."), last=parts.pop(), parent="OMA.R_"+parts.join("_"), ns="OMA.R_"+p.replaceAll(".","_")+"_R1";
  const h="∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),\n"+
    "    G.Connected → G.dist a b = "+originalDistance+" → Fintype.card V ≤ 21 →\n"+
    "    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →\n"+
    "    G.degree a ≤ 2 → G.degree b ≤ 2 →\n"+
    "    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →\n";
  const P=patterns.map(x=>markedPattern(x).pred);
  const decl=[],supp=[],arg="V G a b conn dist cap floor ordinary atA atB near";
  const names=P.map((_,j)=>"p"+j);
  for(let j=0;j<=P.length;j++){
    const constraints=[...P.slice(0,j).map(q=>"¬ "+q),...(j<P.length?[P[j]]:[])];
    decl.push("/-- "+(j<P.length?"The marked diagram "+patterns[j].id+" occurs after excluding earlier diagrams.":"Every listed marked diagram is absent.")+" -/\ndef H"+(j+1)+" : Prop :=\n  "+h+
      constraints.map(q=>"    ("+q+") →\n").join("")+"    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G\n");
    supp.push("h"+(j+1));
  }
  let proof="theorem main : "+supp.map((_,j)=>"H"+(j+1)).join(" → ")+" → "+parent+"."+last+" := by\n"+
    "  intro "+supp.join(" ")+" V _ G _ a b conn dist cap floor ordinary atA atB near\n";
  for(let j=0;j<P.length;j++){
    proof+="  by_cases "+names[j]+" : "+P[j]+"\n  · exact "+supp[j]+" "+arg+" "+names.slice(0,j+1).join(" ")+"\n";
  }
  proof+="  exact "+supp.at(-1)+" "+arg+" "+names.join(" ")+"\n";
  const module=ns.replace("OMA.","OMAReductions.");
  return {path:"reductions/"+p+".R1.lean",ns,module,
    text:"import "+parent.replace("OMA.","OMAReductions.")+"\n\nnamespace "+ns+"\n\nopen SimpleGraph\n\n"+decl.join("\n")+ "\n"+proof+"\nend "+ns+"\n",
    leaves:supp.map((_,j)=>"proofs/"+p+".R1.H"+(j+1)+".lean")};
}

function newLeaf(original, clip, reduced, distance, index, item, patterns, intervals, kernel, target = reduced.ns+".H"+(index+1), growthBridge = null) {
  const growth = growthBridge !== null;
  const direct = growth && original.includes("namespace Erdos64ShortCycles.DirectDistance"+distance+"\n");
  const shell = growth && original.includes("namespace Erdos64ShellCycles.ShellDistance"+distance+"\n");
  const old = direct ? "Erdos64ShortCycles.DirectDistance"+distance : shell ? "Erdos64ShellCycles.ShellDistance"+distance :
    "Erdos64BoundedCycles."+(growth?"GrowthDistance":"LocalDistance")+distance;
  const assumptions = direct ? "independent " : growth && !shell ? "independent smaller " : "";
  const ns = old+"Region"+(index+1);
  const sourceStart = clip.indexOf("namespace "+old+"\n");
  if(sourceStart<0)throw Error("local certificate absent");
  const moduleBody=[kernel,growthBridge].filter(Boolean).map(text=>
    text.slice(text.indexOf("namespace Erdos64BoundedCycles"),text.indexOf("#print axioms")).trim()+"\n\n").join("");
  let s = direct ? "import "+reduced.module+"\n\n"+clip.slice(sourceStart) :
    clip.slice(0,sourceStart).replace(/^import OMAReductions\.[^\n]+/, "import "+reduced.module) +
    (shell ? moduleBody.replaceAll("Erdos64BoundedCycles","Erdos64ShellCycles") : moduleBody) + clip.slice(sourceStart);
  const one=(from,to)=>{if(s.split(from).length!==2)throw Error("nonunique source anchor: "+from.slice(0,90));s=s.replace(from,()=>to);};
  const active = intervals.map(([lo,hi])=>lo===hi?"i = "+lo:lo===0?"i ≤ "+hi:"("+lo+" ≤ i ∧ i ≤ "+hi+")").join(" ∨ ");
  const excluded = item.excluded_patterns;
  const kept = "active i" + excluded.map(id=>" || decide (i = "+id+")").join("");
  const defs="private def active (i : ℕ) : Bool := decide ("+active+")\n\n"+
    "private def kept (i : ℕ) : Bool := "+kept+"\n\n"+
    "private def rowOrder (i : ℕ) : ℕ := if kept i then (fields i).order else 0\n\n";
  one("private def db (i : ℕ) : SearchRow :=\n  let r := fields i\n  ⟨r.order,unpackEdges r.edgeMask r.order",defs+
      "private def db (i : ℕ) : SearchRow :=\n  let r := fields i\n  ⟨rowOrder i,unpackEdges r.edgeMask (rowOrder i)");
  const remarks=patterns.filter(p=>excluded.includes(p.id)||p.id===item.root).map(p=>{
    const {literal, pred, edges}=markedPattern(p);
    return "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem diagram"+p.id+" {V : Type*} {G : SimpleGraph V} {a b : V} :\n"+
      "    (∃ xs, Placement G a b xs (db "+p.id+").order (db "+p.id+").edges) ↔ "+pred+" := by\n"+
      "  have size : (db "+p.id+").order = "+p.order+" := by decide +kernel\n"+
      "  have edges : (db "+p.id+").edges = "+literal+" := by decide +kernel\n"+
      "  rw [size, edges]\n  apply diagram_iff_marked_list\n  intro e he\n"+
      "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he\n"+
      "  rcases he with "+edges.map(()=>"rfl").join(" | ")+" <;> decide\n";
  }).join("\n");
  const localStart=s.indexOf("namespace "+old+"\n");
  const localGood=s.slice(localStart).match(/^private abbrev Good \(i : ℕ\) := (.+) = true$/m);
  if(!localGood)throw Error("local checked-row predicate missing");
  one(localGood[0],remarks+"\nprivate abbrev Good (i : ℕ) := (if active i then "+localGood[1]+" else true) = true");
  const all=s.indexOf("private theorem allRows ",localStart), later=s.indexOf("set_option maxRecDepth",all);
  const extract=s.slice(all,later), total=Number(extract.match(/\(i : Fin (\d+)\)/)[1]);
  const witness=extract.match(/simpa using ([^\n]+)/)[1];
  const sound=extract.slice(extract.indexOf("  apply "),extract.indexOf("  simpa using "));
  if(!sound.startsWith("  apply ") || sound.trim().split("\n").length!==2)throw Error("local row soundness derivation differs");
  const exc=excluded.map((id,j)=>"(no"+j+" : ¬ "+markedPattern(patterns.find(z=>z.id===id)).pred+")").join("\n    ");
  const allThm="private theorem allRows {V : Type*} {G : SimpleGraph V} {a b : V}\n    "+
    (exc?exc+"\n    ":"")+"(i : Fin "+total+") (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :\n"+
    "    guardedRowValid db guard 21 i = true := by\n"+
    "  by_cases live : active i = true\n"+
    "  · "+sound.trim().replace("\n  apply ","\n    apply ")+"\n"+
    "    have ok : Good i := by simpa using "+witness+"\n"+
    "    simpa [Good, live] using ok\n"+
    "  · have dead : active i = false := by cases h : active i <;> simp_all\n"+
    excluded.map((id,j)=>"    by_cases hit"+j+" : i.val = "+id+"\n    · exact (no"+j+" (diagram"+id+".mp (by simpa only [hit"+j+"] using present))).elim\n").join("")+
    "    obtain ⟨xs, placed⟩ := present\n"+
    "    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead"+excluded.map((_,j)=>", hit"+j).join("")+"])).elim\n\n";
  s=s.slice(0,all)+allThm+s.slice(later);
  const signature=s.indexOf("theorem complete {V : Type",all),finish=s.indexOf("end "+old,signature);
  if(signature<0||finish<signature)throw Error("missing completion shape");
  const oldTheorem=s.slice(signature,finish), cut=oldTheorem.indexOf(" : Dyadic G :=");
  if(cut<0)throw Error("statement differs");
  const positive=patterns.find(p=>p.id===item.root);
  let header=oldTheorem.slice(0,cut);
  if(direct)header=header.replace("(connected : G.Connected)", "(reachable : G.Reachable a b)")+
    "\n    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)";
  if(exc)header+="\n    "+exc;
  if(positive)header+="\n    (yes : "+markedPattern(positive).pred+")";
  const unusedConn = positive ? header.replace("(connected : G.Connected)","(_connected : G.Connected)")
    .replace("(reachable : G.Reachable a b)","(_reachable : G.Reachable a b)") : header;
  const guardCall=direct ? /directMatrixGrowthGuard matrixProgram growthWord (\d+) 21/ : shell ? /shellGrowthGuard matrixProgram growthWord (\d+) 21/ : /growthGuard programs growthWord (\d+) 21/;
  const growthFuel=growth ? Number(clip.slice(sourceStart).match(guardCall)[1]) : 0;
  const theorem=direct ? "direct_search_from_marked_row" : shell ? "shell_search_from_marked_row" : growth ? "growth_search_from_marked_row" : "local_search_from_marked_row";
  const advice=growth ? assumptions+(shell||direct?"matrixProgram":"programs")+" growthWord "+growthFuel+" " : "";
  const finishProof=unusedConn+" : Dyadic G := by\n"+
    "  apply "+theorem+" (total := "+total+") (root := "+item.root+") G\n"+
    "    distance cap floor ordinary atA atB near "+advice+"db witness (by decide)\n"+
    (positive?"  · exact diagram"+positive.id+".mpr yes\n":
      "  · exact "+(direct?"marked_root_of_reachability reachable":"marked_root_of_distance G connected")+" (by decide : 0 < "+distance+") distance (db "+item.root+") ["+Array.from({length:distance+1},(_,j)=>j).join(",")+"] (by decide +kernel)\n")+
    "  · exact allRows "+excluded.map((_,j)=>"no"+j).join(" ")+"\n\n";
  s=s.slice(0,signature)+finishProof+s.slice(finish);
  s=s.replaceAll(old,ns);
  const last=s.indexOf("theorem OMA.solution :");
  const names=excluded.map((_,j)=>"no"+j).concat(positive?["yes"]:[]);
  s=s.slice(0,last)+"theorem OMA.solution : "+target+" := by\n"+
    "  intro V _ G _ a b conn distance cap floor ordinary atA atB near "+assumptions+names.join(" ")+"\n"+
    "  exact "+ns+".complete G conn distance cap floor ordinary atA atB near "+assumptions+names.join(" ")+"\n";
  if(s.includes("#print axioms")||s.includes("import ExplicitGraphCore")||s.includes("\nsorry"))throw Error("research-only instruction reached submission");
  return s;
}

export {clipBlocks, markedPattern, newLeaf};

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
const worker = fileURLToPath(new URL("../", import.meta.url));
const destination = process.argv[2];
if (!destination) throw Error("expected output repository directory");
const read = p => readFileSync(join(worker,p), "utf8");
const hash = s => createHash("sha256").update(s, "utf8").digest("hex");
const stock = JSON.parse(read("checker/verified-stock-packet.json"));
const plan = JSON.parse(read("checker/marked-distance-partitions.json"));
const exact = JSON.parse(read("checker/marked-packet.json"));
const kernel = read("conditional/ConditionalRows.lean");
const paths = new Set();
function write(path,s) {
  const e = exact.files.find(k=>k.path===path);
  if (!e || hash(s)!==e.sha256 || Buffer.byteLength(s)!==e.bytes || e.bytes>512*1024 || paths.has(path)) throw Error("output differs: "+path);
  paths.add(path);
  mkdirSync(dirname(join(destination,path)),{recursive:true});
  writeFileSync(join(destination,path),s,"utf8");
}
for (const i of [0,1,6]) {
  const path=stock.files[i].path;
  write(path,read("proved-packet/"+path));
}
for(let distance=2;distance<=5;distance++){
  const data=plan[distance-2], originalPath=stock.files[distance].path;
  const original=read("proved-packet/"+originalPath);
  if (hash(original)!==stock.files[distance].sha256) throw Error("original source differs");
  const group=newReduction(originalPath,distance,data.patterns);
  write(group.path,group.text);
  for(let j=0;j<data.cases.length;j++){
    const c=data.cases[j], record=exact.regions.find(q=>q.distance===distance&&q.case===j+1);
    const ids=record.intervals.flatMap(([lo,hi])=>Array.from({length:hi-lo+1},(_,j)=>lo+j));
    if(ids.length!==c.rows || hash(ids.join("\n")+"\n")!==c.ids_sha256) throw Error("case intervals differ");
    const clipped=clipBlocks(original,record.intervals,c.excluded_patterns,data.rows,hash);
    for(const [k,v] of Object.entries(clipped.receipt)) if(JSON.stringify(record[k])!==JSON.stringify(v)) throw Error("clipped block mismatch: "+k);
    write(group.leaves[j],newLeaf(original,clipped.source,group,distance,j,c,data.patterns,record.intervals,kernel));
  }
}
if(paths.size!==16||paths.size!==exact.files.length)throw Error("incomplete packet");
console.log(JSON.stringify({files:paths.size,active_rows:exact.regions.reduce((n,r)=>n+r.active,0),untouched_far_rows:7471}));
}
