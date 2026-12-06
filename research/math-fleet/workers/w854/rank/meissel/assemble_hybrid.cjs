"use strict";

const moduleOrder = [
  "compact/CompactDonor",
  "compact/CompactBands",
  "wide/WideRanks",
  "meissel/SmallWheel",
  "meissel/W854ShortPeriod",
  "meissel/W854MeisselBridge",
  "meissel/IndexedPairs",
  "meissel/IndexedTable",
  "meissel/IndexedGroup0",
  "meissel/IndexedGroup1",
  "meissel/IndexedGroup2",
  "meissel/IndexedGroup3",
  "meissel/IndexedGroup4",
  "meissel/IndexedGroup5",
  "meissel/IndexedGroup6",
  "meissel/IndexedGroup7",
  "meissel/RoughAnchors",
  "meissel/HybridRanks",
  "meissel/AnchorAssembly",
  "meissel/IndexedAssembly",
  "meissel/CanonicalHybrid"
];

function assemble(modules) {
  const known = new Set(moduleOrder.map(p => p.split("/").pop()));
  const first = "OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1";
  const imports = new Set([first]);
  const sections = [];
  for (const name of moduleOrder) {
    const source = modules[name];
    if (typeof source !== "string") throw Error("Missing module " + name);
    const clean = source.split("\n").filter(line => {
      const match = /^import (\S+)\s*$/.exec(line);
      if (match) {
        const lib = match[1];
        if (/^Mathlib(?:\.|$)/.test(lib) || lib === first) imports.add(lib);
        else if (!known.has(lib)) throw Error("Unknown dependency " + lib);
        return false;
      }
      return !/^#print axioms /.test(line);
    }).join("\n").trim();
    sections.push("section\n" + clean + "\nend");
  }
  const credit = "/-! Four forward prime-counting traps for slopes 16 to 19. The 64 Meissel counts use the rank identity and wheel algorithms from upstream #125387 and #30900. Segmented relative counts turn the anchors into 817 trajectory ranks using the algorithms in #167887, #168753 and #188865. Each imported argument retains its original attribution. -/";
  const txt = Array.from(imports).map(lib => "import " + lib).join("\n") + "\n\n" + credit + "\n\n" + sections.join("\n\n") + "\n";
  if ((txt.match(/^theorem OMA\.solution : OMA\.R_OeisA247824_conjecture_2_R2_H2_R1\.H1 := by$/gm) || []).length !== 1) throw Error("Target did not match");
  if ((txt.match(/\(W854\.Hybrid\.q\d+_\d+ W854\.IndexedAssembly\.exactAnchors\)\.ge/g) || []).length !== 817) throw Error("Missing a trajectory rank");
  if (/\b(?:sorry|admit|unsafe|native_decide)\b/.test(txt) || /^set_option\s+\S+\s+\d+\s*$/m.test(txt)) throw Error("Unexpected proof placeholder or option");
  return txt;
}

if (typeof module !== "undefined") {
  module.exports = {moduleOrder, assemble};
  if (require.main === module) {
    const path = require("node:path"), fs = require("node:fs");
    const inputs = Object.fromEntries(moduleOrder.map(p => [p, fs.readFileSync(path.join(__dirname, "..", p+".lean"), "utf8")]));
    fs.writeFileSync(path.join(__dirname, "OeisA247824.conjecture_2.R2.H2.R1.H1.lean"), assemble(inputs));
  }
}
