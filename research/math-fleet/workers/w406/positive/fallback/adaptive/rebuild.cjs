"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const {arithmetic} = require("../../../zero/direct/verify_847.cjs");
const {makeAdaptiveChecker, coverPrices} = require("../../../zero/frontier/render_adaptive.cjs");
const {priceAt} = require("../../../zero/frontier/retune_roots.cjs");

const leaf = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean";
const root = {level:44,b:"71",D:"268435456",X:["13","19","43","61","71"]};
function gitBlob(bytes) {
  return crypto.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
}

function compactPrices(state, price, arithmetic) {
  const lower = BigInt(state.b), D = BigInt(state.D), xs = state.X.map(BigInt);
  const z = BigInt(price.z), oldH = BigInt(price.H), oldM = BigInt(price.M), oldA = price.a.map(BigInt);
  const K = 6n * xs.reduce((product, f) => product * f, 1n);
  const min = (a,b) => a < b ? a : b, max = (a,b) => a > b ? a : b;
  const ceil = (a,b) => (a+b-1n)/b;
  const P100 = 1n << 100n;
  const eDen = z <= 127n ? 378n : z <= 8191n ? 24570n : z <= 131071n ? 393210n :
    z <= 524287n ? 1572858n : z <= 2147483647n ? 6442450938n :
    z <= 2305843009213693951n ? 6917529027641081850n : 1856910058928070412348686330n;
  function vector(H, M) {
    const floor = ceil(2n*M,H-1n);
    return oldA.map(a => max(floor, ceil(a*M,oldM)));
  }
  function budget(H, M, a) {
    const cap=max(2097153n,min(H,6n*z-1n));
    const sum=a.reduce((sum,x)=>sum+x,0n);
    return ((eDen*M + 8n*cap*M + sum*cap*eDen)*P100 + cap*eDen*M)*K <
      (K-D)*cap*eDen*M*P100;
  }
  if (!budget(oldH, oldM, oldA)) throw Error("old budget invalid");
  let lo = 2n, hi = oldH;
  while (lo < hi) {
    const mid=(lo+hi)/2n;
    if(budget(mid, oldM, vector(mid, oldM))) hi=mid; else lo=mid+1n;
  }
  const H=min(oldH,max(lo+max(2n,lo/16n),z));
  for(let shift=4n;shift<=112n;shift++) {
    const M=1n<<shift, a=vector(H,M);
    if(!budget(H,M,a)) continue;
    const failure=arithmetic.price(lower,D,xs,z,H,M,a);
    if(failure)throw Error("exact compact price: "+failure+" at "+[state.level,lower,D,...xs]);
    return {z:String(z),H:String(H),M:String(M),a:a.map(String)};
  }
  throw Error("could not quantize original price");
}

function renderPriceChunks(rows, maximumNodes) {
  const key = s => [s.level, s.b, s.D, ...s.X].join("/");
  const records = new Map(rows.map(row => [key(row.s), row]));
  if (records.size !== rows.length) throw Error("unexpected repeated state");
  const chunks = [];
  const covered = new Set();
  function emit(fragment) {
    const cutMap = new Map(fragment.cuts.map(i => [key(chunks[i].state), i]));
    const used = new Set(), prices = [];
    function preorder(row) {
      const k = key(row.s);
      if (cutMap.has(k)) { used.add(cutMap.get(k)); return; }
      if (covered.has(k)) throw Error("repeated certified state");
      covered.add(k);
      if (row.terminal) return;
      prices.push(row.p);
      for (const s of row.children) preorder(records.get(key(s)));
    }
    const before=covered.size;
    preorder(fragment.row);
    if (covered.size - before !== fragment.size || used.size !== cutMap.size)
      throw Error("cut coverage disagrees with the adaptive tree");
    const i = chunks.length;
    chunks.push({state:fragment.row.s, cuts:[...used], prices, states:fragment.size});
    return i;
  }
  function split(row) {
    const pieces=(row.children || []).map(s=>split(records.get(key(s))));
    const fragment={row, size:1+pieces.reduce((s,p)=>s+p.size,0), cuts:[]};
    for (const part of pieces.sort((a,b)=>b.size-a.size)) {
      if(fragment.size>maximumNodes) {
        fragment.cuts.push(emit(part));
        fragment.size-=part.size;
      } else fragment.cuts.push(...part.cuts);
    }
    return fragment;
  }
  const root=emit(split(rows.at(-1)));
  if(covered.size!==rows.length)throw Error("incomplete adaptive coverage");
  const out=[
    "/- Explicit verified prices for the zero-three descendants of the 44/71 state.",
    "The original W114 mathematical node and successor predicates perform every check. -/",
    "private def explicitPolicy (rows : Array LocalPrices) : Policy ℕ := fun _ _ i =>",
    "  ((rows[i]?).getD ⟨0,0,0,[]⟩, i+1)",
    ""
  ];
  for(const [i,group] of chunks.entries()) {
    const s=group.state;
    out.push("private def aState"+i+" : State := ("+s.level+","+s.b+","+s.D+",["+s.X.join(",")+"])",
      "private def aPrices"+i+" : Array LocalPrices := #[");
    const rows=group.prices.map(p=>"  ⟨"+p.z+","+p.H+","+p.M+",["+p.a.join(",")+"]⟩");
    if(rows.length)out.push(rows.join(",\n"));
    out.push("]","set_option maxRecDepth 32768 in","set_option maxHeartbeats 10000000 in",
      "private theorem aValid"+i+" : StateValid aState"+i+" :=",
      "  verifyPolicyChunk aState"+i+" ["+group.cuts.map(c=>"⟨aState"+c+",aValid"+c+"⟩").join(",")+"]",
      "    (explicitPolicy aPrices"+i+") 0 0 (by decide +kernel)","");
  }
  const s=chunks[root].state;
  out.push("private def s13 : State := ("+s.level+","+s.b+","+s.D+",["+s.X.join(",")+"])",
    "private theorem v13 : StateValid s13 := aValid"+root,"");
  return {source:out.join("\n"), chunks:chunks.map(g=>({state:g.state,cutCount:g.cuts.length,states:g.states,prices:g.prices.length}))};
}

function rebuild() {
  const original = fs.readFileSync(path.join(__dirname, "..", "proofs", leaf));
  if (gitBlob(original) !== "66a841f3abaedd6563aa8b94884cfcca37f4f9aa") throw Error("wrong registered source");
  const source = original.toString("utf8");
  const suggest = arithmetic(source);
  const result = makeAdaptiveChecker(suggest, priceAt, coverPrices).prove(root, 10_000);
  if (!result.ok || result.count !== 2923 || result.term !== 712) throw Error("unexpected root replay");
  const verify=arithmetic(source);
  const cert = result.rows.map(row => {
    if(row.terminal) {
      const product=row.s.X.reduce((v,f)=>v*BigInt(f),6n);
      if(BigInt(row.s.D)<product) throw Error("invalid terminal");
      return row;
    }
    const p = compactPrices(row.s, row.p, verify);
    const kids = verify.successor(BigInt(row.s.b),BigInt(row.s.D),row.s.X.map(BigInt),BigInt(p.z))
      .map(([b,D,X])=>({level:row.s.level-1,b:String(b),D:String(D),X:X.map(String)}));
    if(JSON.stringify(kids)!==JSON.stringify(row.children)) throw Error("unaccounted successor");
    return {s:row.s,p,children:kids};
  });
  const encoded = renderPriceChunks(cert,36);
  const n=source.lastIndexOf("namespace MathFleet.W114.ZeroThree.Branch61Compact");
  const a=source.indexOf("private def s0 : State :=",n), b=source.indexOf("private def s14 : State :=",a);
  if(n<0 || a<n || b<a)throw Error("cannot find original 44/71 certificate");
  const bytes=Buffer.from(source.slice(0,a)+encoded.source+"\n"+source.slice(b),"utf8");
  if(bytes.length>524288)throw Error("registered source exceeds the upstream limit");
  const summary={leaf,source_blob:gitBlob(original),candidate_blob:gitBlob(bytes),candidate_bytes:bytes.length,
    candidate_sha256:crypto.createHash("sha256").update(bytes).digest("hex"),
    root,states:result.count,terminal:result.term,prices:result.count-result.term,
    edges:cert.reduce((sum,row)=>sum+(row.children || []).length,0),
    chunks:encoded.chunks,proposal_metrics:suggest.metrics,exact_replay_metrics:verify.metrics};
  return {bytes,summary};
}
if (require.main === module) {
  const {bytes,summary}=rebuild();
  const candidate=path.join(__dirname,"proofs",leaf);
  if(process.argv[2]==="--emit") fs.writeFileSync(candidate,bytes);
  else if(!bytes.equals(fs.readFileSync(candidate))) throw Error("checked-in registered candidate differs");
  console.log(JSON.stringify(summary,null,2));
}
module.exports = {rebuild};
