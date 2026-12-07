"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
function extractProof(source,checkedCore,variant){
 const files=[...source.matchAll(/lemma (s\d+_\d+) : C (\(0x[0-9a-f]+,0x[0-9a-f]+\)) :=\s*(ck \d+ "[A-Za-z0-9+/]+")/g)];
 if(files.length!==1110)throw Error("All packet statements are required");
 const start=source.indexOf("private def clipped "),end=source.indexOf("namespace P1\n",start);if(start<0||end<start)throw Error("No shared implementation");
 const exportGeom=variant==="sparse"?`theorem sparse_blue_geometry {c : Nat → Bool} (hn : ¬ Goal 218 c) (xs : List Nat)\n    (hxs : ∀ x ∈ xs, x < 218 ∧ c x = true) {b : Nat} (hb : Fact 218 c false 0 b) :\n    Fact 218 c false 0 (blueFromReds xs b) := blueFromReds_ok hn xs hxs hb\n#print axioms OMA.W315FirstRed.sparse_blue_geometry\n\n`:"";
 const levels=[0,55,221].map(k=>{const m=files[k];return `set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem ${variant}_guard_${k} : ClosedState 218 ${m[2]} :=\n  ${m[3]}\n#print axioms OMA.W315FirstRed.${variant}_guard_${k}\n`});
 const syntax=source.slice(start,end).replaceAll("∃ x ∈ xs, i = f x","∃ x, x ∈ xs ∧ i = f x").replaceAll("∀ i ∈ xs, i < 218 ∧ c i = true","∀ i, i ∈ xs → i < 218 ∧ c i = true").replaceAll("∀ i ∈ remaining, i ∈ xs","∀ i, i ∈ remaining → i ∈ xs");
 return checkedCore+syntax+exportGeom.replace("∀ x ∈ xs, x < 218 ∧ c x = true","∀ x, x ∈ xs → x < 218 ∧ c x = true")+levels.join("\n")+"\nend OMA.W315FirstRed\n";
}
const [original,candidate,fullChecker,out] = process.argv.slice(2);
const pins = {"sparse":"ce0926e01f51eda64594e18c81cea3e55bd3b15e5999c97cbd1d0b479b6f8d4f","reference":"067f305a8d97207c7cb27e0eb8c14e402c31fbe3925e49401443fd1249480f53","original_source":"78cebda6dd7911655f16c08fc82d3e241363ee3e814ca143836596238e0d9c0d","candidate_source":"f62a320440756d2c706d06ad090651201cd3f5d3b6c3b8b82626ee0063bbbded","accepted_core":"e9d60b27116dbfc9d7f5181152a706fcee109fee98f74cf4ae1f83ec113eb8d5","used_core_prefix":"394a2294d99bf1d7eea623e6b38f4816958401a4a7f7173d4c2429a338985241"};
const hash = s => crypto.createHash("sha256").update(s).digest("hex");
const read = (f,h) => {const b=fs.readFileSync(f);if(hash(b)!==h)throw Error("Source mismatch "+f);return b.toString("utf8");};
const full = read(fullChecker,pins.accepted_core);
const stop = full.indexOf("private def packet",full.indexOf("\ntheorem br "));
if(stop<0)throw Error("Missing original portable closed-state branch proof");
const core=full.slice(0,stop).replace("import Init.Omega\n","import Init.Omega\nimport Init.Data.List.Lemmas\n");
if(hash(core)!==pins.used_core_prefix)throw Error("Unexpected portable core");
fs.mkdirSync(out);
for(const [file,pin,kind,module,expected] of [[original,pins.original_source,"original","OriginalGuards",pins.reference],[candidate,pins.candidate_source,"sparse","SparseGuards",pins.sparse]]){
 const s=extractProof(read(file,pin),core,kind);
 if(hash(s)!==expected)throw Error("Constructed Lean module differs "+module);
 fs.writeFileSync(path.join(out,module+".lean"),s);
}
