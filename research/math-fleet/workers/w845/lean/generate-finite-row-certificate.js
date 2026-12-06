"use strict";

// Run beside generate-finite-signing.js:
// node generate-finite-row-certificate.js seed.json FiniteSigning131.lean FiniteSigning131Expected.lean FiniteSigningRows.lean OUTPUT
// Emits a self-contained candidate plus the same independent expected target.
function pack(seed, canonical, expectedTemplate, generic, generate) {
  const result = generate(seed,canonical,expectedTemplate);
  const masks = result.source.match(/  let masks : Array ℕ := (#[^\n]+)/);
  const history = result.source.match(/  let history : Array \(Array ℤ\) := (#[\s\S]*?)\n  let row \(i : ℕ\)/);
  const declaration = result.source.match(/theorem finite_signing\d+ :\n([\s\S]*?) := by\n  obtain/);
  if (!masks || !history || !declaration || !generic.includes("theorem of_certificate")) {
    throw Error("unexpected certificate or generic theorem");
  }
  const source = generic.trimEnd() + "\n\nnamespace MathFleet.W845\n\n" +
    "open PowerSeries OMA.S_mo_151173\n\n" +
    "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" +
    "/-- Finite kernel certificate from the W845 search begun with @grigiq's degree-112 seed. -/\n" +
    "theorem finite_signing" + result.horizon + " :\n" + declaration[1] + " := by\n" +
    "  let masks : Array ℕ := " + masks[1] + "\n" +
    "  let history : Array (Array ℤ) := " + history[1] + "\n" +
    "  apply FiniteSigningRows.of_certificate " + result.horizon + " masks history\n" +
    "  refine ⟨?_, ?_, ?_⟩\n" +
    "  · decide +kernel\n" +
    "  · intro i\n    fin_cases i <;> decide +kernel\n" +
    "  · decide +kernel\n\nend MathFleet.W845\n";
  return {...result,source};
}
module.exports = {pack};
if (require.main === module) {
  const fs = require("node:fs"), path = require("node:path");
  const [input,canonical,expected,generic,out] = process.argv.slice(2);
  if (!out) throw Error("expected four input paths and an output directory");
  const read = p => fs.readFileSync(p,"utf8");
  const result = pack(JSON.parse(read(input)),read(canonical),read(expected),read(generic),
    require("./generate-finite-signing.js").generate);
  fs.mkdirSync(out,{recursive:true});
  fs.writeFileSync(path.join(out,"FiniteSigning"+result.horizon+".lean"),result.source);
  fs.writeFileSync(path.join(out,"FiniteSigning"+result.horizon+"Expected.lean"),result.expected);
  process.stdout.write(JSON.stringify({horizon:result.horizon,shifted:result.shifted,counts:result.counts})+"\n");
}
