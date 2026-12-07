#!/usr/bin/env node
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const [input,output]=process.argv.slice(2);
const source=fs.readFileSync(input,"utf8");
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
if(sha(source)!=="e0cd8ed24b8d89ee91226847d30bf059c89cceaa27309f23dcfa2ac56641ea33") throw Error("unexpected full parent source");
const read=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
const change=(source,lemmas,head,shortProof) => {
  function replace(a,b) {
    if(source.split(a).length!==2) throw Error("missing or repeated anchor: "+a);
    source=source.replace(a,b);
  }
  replace("-- Unverified greedy cost reconstructor",head+"-- Unverified greedy cost reconstructor");
  replace("(hch : ∀ s ∈ genChildren b D xs z, Valid l","(hch : ∀ s ∈ activeChildren l b D xs z, Valid l");
  replace("private abbrev W (l b c D",lemmas+"private abbrev W (l b c D");
  replace("      have hlo1 : b < 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := hy1 ▸ hlo",
    "      let lower := activeLower l b D xs\n      let search := if lower < y then lower else b\n      have search_lt : search < y := by dsimp only [search]; split <;> omega\n      have hlo1 : search < 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := hy1 ▸ search_lt");
  const start=source.indexOf("      have hgap : ¬ z ≤ b+1 := by omega\n      refine ⟨rfl, y :: vs'");
  const end=source.indexOf("\n\n\n/-- The conservative candidate enumeration",start);
  if(start<0||end<0)throw Error("missing zero-node completion");
  source=source.slice(0,start)+shortProof+source.slice(end);
  replace("abbrev successorList := genChildren","abbrev successorList := activeChildren");
  if(source.split("successorList b D xs r.cutoff").length!==3)throw Error("unexpected successor uses");
  return source.replaceAll("successorList b D xs r.cutoff","successorList l b D xs r.cutoff");
};
const result=change(source,read("arithmetic.lean.inc"),read("lower.lean.inc"),read("elided.lean.inc").trimEnd());
if(Buffer.byteLength(result)!==522144||sha(result)!=="9d6d13f0be169acddc9a13aa922c1354948053d1cba91ac34c2969b5f57b02f9")
  throw Error("terminal-pruned source differs from its pinned candidate");
fs.writeFileSync(output,result);
