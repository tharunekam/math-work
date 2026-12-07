"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
function extractProof(source,preamble,variant){
 const files=[...source.matchAll(/lemma (s\d+_\d+) : C (\(0x[0-9a-f]+,0x[0-9a-f]+\)) :=\s*(ck \d+ "[A-Za-z0-9+/]+")/g)];
 if(files.length!==1110)throw Error("All packet statements are required");
 const start=source.indexOf("namespace OMA.W315FirstRed\n"),end=source.indexOf("namespace P1\n",start);if(start<0||end<start)throw Error("No shared implementation");
 const exportGeom=variant==="sparse"?`theorem sparse_blue_geometry {c : Nat → Bool} (hn : ¬ Goal 218 c) (xs : List Nat)\n    (hxs : ∀ x ∈ xs, x < 218 ∧ c x = true) {b : Nat} (hb : Fact 218 c false 0 b) :\n    Fact 218 c false 0 (blueFromReds xs b) := blueFromReds_ok hn xs hxs hb\n#print axioms OMA.W315FirstRed.sparse_blue_geometry\n\n`:"";
 const levels=[0,55,221].map(k=>{const m=files[k];return `set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem ${variant}_guard_${k} : ClosedState 218 ${m[2]} :=\n  ${m[3]}\n#print axioms OMA.W315FirstRed.${variant}_guard_${k}\n`});
 return preamble+"set_option exponentiation.threshold 1024\n\n"+source.slice(start,end)+exportGeom+levels.join("\n")+"\nend OMA.W315FirstRed\n";
}
const [original,candidate,terminal,out] = process.argv.slice(2);
const pins = {"sparse":"7089b55eef3c0745db1ea4920e6781780eecbf29db60bd4d06fce2951daabce3","reference":"4b441215fbc45c350d6615519830d877c3640f0debf2ebe031e1927d506a4d9d","original_source":"78cebda6dd7911655f16c08fc82d3e241363ee3e814ca143836596238e0d9c0d","candidate_source":"f62a320440756d2c706d06ad090651201cd3f5d3b6c3b8b82626ee0063bbbded","preamble":"0de3ff9cf702ca84fe327b871b9ed22b5f4bd1cd01f9738865a67e6fe785330a","terminal_source":"c83bb34355cf7b695322f14025677319ef513ff5c494c27a427d1f4d090fabfa"};
const hash = s => crypto.createHash("sha256").update(s).digest("hex");
const read = (f,h) => {const b=fs.readFileSync(f);if(hash(b)!==h)throw Error("Source mismatch "+f);return b.toString("utf8");};
const raw=read(terminal,pins.terminal_source),preamble=raw.slice(0,raw.indexOf("/-!"));
if(hash(preamble)!==pins.preamble)throw Error("Changed Lean preamble");
fs.mkdirSync(out);
for(const [file,pin,kind,module,expected] of [[original,pins.original_source,"original","OriginalGuards",pins.reference],[candidate,pins.candidate_source,"sparse","SparseGuards",pins.sparse]]){
 const s=extractProof(read(file,pin),preamble,kind);
 if(hash(s)!==expected)throw Error("Constructed Lean module differs "+module);
 fs.writeFileSync(path.join(out,module+".lean"),s);
}
