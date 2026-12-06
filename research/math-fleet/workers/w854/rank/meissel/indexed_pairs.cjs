"use strict";

function buildIndexedProof(inputs, chunk = 1024) {
  const maxN = Math.ceil((1 + Math.max(...inputs.map(row => row[2]))) / chunk) * chunk;
  const bound = 710000;
  const flags = new Uint8Array(bound + 1).fill(1);
  flags[0] = flags[1] = 0;
  for (let p = 2; p * p <= bound; p++) {
    if (flags[p]) for (let v = p*p; v <= bound; v += p) flags[v] = 0;
  }
  const ranks = new Uint32Array(bound+1), blocks = [];
  for (let n=0; n<maxN; n+=chunk) blocks.push([]);
  for (let p=1; p<=bound; p++) {
    ranks[p] = ranks[p-1] + flags[p];
    if (p < maxN && flags[p]) blocks[Math.floor(p/chunk)].push([p, ranks[p-1]]);
  }
  const cap = "";
  const header = "open CompactRank10425Wheel W854.IndexedPairs\n\nprivate abbrev table := WheelTableA10425.fast\nprivate abbrev test := WheelTableA10425.prime\n";
  let cache = "import IndexedPairs\n\nnamespace W854.IndexedTable\n"+header+cap+"\n";
  const cachePrefix = i => "prefix"+(i+1);
  blocks.forEach((pairs,i) => {
    const base = i*chunk;
    cache += "def b"+i+" : List (ℕ × ℕ) := ["+pairs.map(row => "("+row.join(",")+")").join(",")+"]\n";
    cache += "private theorem e"+i+" : encode table test (List.range' "+base+" "+chunk+") = b"+i+" := by decide +kernel\n";
    cache += "def "+cachePrefix(i)+" := "+(i===0?"b0":cachePrefix(i-1)+" ++ b"+i)+"\n";
    cache += "theorem e"+cachePrefix(i)+" : encode table test (List.range' 0 "+(base+chunk)+") = "+cachePrefix(i)+" :=\n  ";
    cache += i===0 ? "e0\n\n" : "encode_interval_join table test 0 "+base+" "+chunk+" _ _ e"+cachePrefix(i-1)+" e"+i+"\n\n";
  });
  cache += "end W854.IndexedTable\n\n#print axioms W854.IndexedTable.e"+cachePrefix(blocks.length-1)+"\n";
  const files = {"IndexedTable.lean":cache}, evidence = [], seen = new Set();
  for (let g=0; g<inputs.length; g+=8) {
    let s = "import IndexedTable\n\nnamespace W854.IndexedGroup"+Math.floor(g/8)+"\n"+header+"open W854.IndexedTable\n"+cap+"\n";
    for (const [x,y,z,expected] of inputs.slice(g,g+8)) {
      const last = Math.floor(z/chunk);
      let tree = "", running = 0, counted = 0;
      const check = [];
      for (let i=0; i<=last; i++) {
        let pairs = 0, qs = 0, ps = 0;
        for (const [p,j] of blocks[i]) {
          if (y < p && p <= z) {
            const q = Math.floor(x/p);
            if (q>bound || j>ranks[q]) throw Error("Invalid bounded rank.");
            counted++; seen.add(q);
            pairs += ranks[q]-j; qs += ranks[q]; ps += j;
          }
        }
        const nm = "v"+x+"_"+i;
        s += "private theorem "+nm+" : currentSum table "+x+" "+y+" "+z+" b"+i+" = "+pairs+" := by decide +kernel\n";
        tree = i===0 ? nm : "(sum_join table "+x+" "+y+" "+z+" "+tree+" "+nm+")";
        running += pairs; check.push([qs,ps,pairs]);
      }
      if (running !== expected) throw Error("Semiprime mismatch at "+x);
      evidence.push({x,y,z,pairs:expected,terms:counted,blocks:check});
      s += "\ntheorem v"+x+" : semiprimePart table test "+x+" "+y+" 0 ("+z+"+1) = "+expected+" :=\n  to_semiprime table test "+x+" "+y+" "+z+" "+((last+1)*chunk)+" "+expected+" (by decide) e"+cachePrefix(last)+"\n    "+tree+"\n\n";
    }
    s += "end W854.IndexedGroup"+Math.floor(g/8)+"\n";
    for (const row of inputs.slice(g,g+8)) s += "\n#print axioms W854.IndexedGroup"+Math.floor(g/8)+".v"+row[0];
    files["IndexedGroup"+Math.floor(g/8)+".lean"] = s+"\n";
  }
  let join = "import AnchorAssembly\n"+Array.from({length:Math.ceil(inputs.length/8)},(_,i)=>"import IndexedGroup"+i).join("\n")+"\n\nnamespace W854.IndexedAssembly\nopen W854.MeisselAssembly CompactRank10425Wheel\n\n";
  join += "private abbrev R (r : ℕ × ℕ × ℕ × ℕ) : Prop := semiprimePart WheelTableA10425.fast WheelTableA10425.prime r.1 r.2.1 0 (r.2.2.1+1) = r.2.2.2\n";
  join += "private def Good (rs : List (ℕ × ℕ × ℕ × ℕ)) : Prop := ∀ r ∈ rs, R r\n";
  join += "private theorem prepend (r : ℕ × ℕ × ℕ × ℕ) {t : List (ℕ × ℕ × ℕ × ℕ)} (h : R r) (hs : Good t) : Good (r :: t) := by\n  intro q hq\n  rcases List.mem_cons.mp hq with eq | mem\n  · subst q\n    exact h\n  · exact hs q mem\n";
  join += "private theorem empty : Good [] := by simp [Good]\n\n";
  let leaves = "empty";
  for (let i=inputs.length-1; i>=0; i--) {
    const row=inputs[i];
    leaves="(prepend ("+row.join(",")+") W854.IndexedGroup"+Math.floor(i/8)+".v"+row[0]+" "+leaves+")";
  }
  join += "private theorem allRows : Good semiprimeRows :=\n  "+leaves+"\n\ntheorem allPairs : SemiprimeAnchors := by\n  intro x y z s h\n  exact allRows (x,y,z,s) h\n\ntheorem exactAnchors : W854.Hybrid.AnchorCounts := all64 allPairs\nend W854.IndexedAssembly\n\n#print axioms W854.IndexedAssembly.exactAnchors\n";
  files["IndexedAssembly.lean"] = join;
  for (const name of Object.keys(files)) {
    files[name] = files[name].replace(/^(?=(?:private )?(?:theorem|def) )/gm,
        "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 6000000 in\n");
  }
  return {files,evidence:{bound,block_width:chunk,max_exclusive:maxN,prime_rows:blocks.reduce((n,b)=>n+b.length,0),dense_integer_positions:inputs.reduce((n,r)=>n+r[2]+1,0),prime_terms:evidence.reduce((n,r)=>n+r.terms,0),unique_quotients:seen.size,total_pairs:evidence.reduce((n,r)=>n+r.pairs,0),anchors:evidence}};
}

if (typeof module !== "undefined") {
  module.exports = {buildIndexedProof};
  if (require.main === module) {
    const fs = require("node:fs");
    const path = require("node:path");
    const rows = JSON.parse(fs.readFileSync(path.join(__dirname,"all-anchors.json"),"utf8"));
    const ids = new Set(rows.certificate.anchors_64.map(row=>row.x));
    const inputs = rows.certificate.all_817.filter(row=>ids.has(row.x)).map(r=>[r.x,r.y,r.z,r.semiprimes]);
    const {files,evidence} = buildIndexedProof(inputs);
    for (const [name,body] of Object.entries(files)) fs.writeFileSync(path.join(__dirname,name),body);
    fs.writeFileSync(path.join(__dirname,"indexed-pair-replay.json"),JSON.stringify(evidence)+"\n");
  }
}
