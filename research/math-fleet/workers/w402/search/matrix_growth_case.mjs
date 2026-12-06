import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { materializeGrowth } from "./physical_growth_case.mjs";

const [originalPath, explicitPath, manifestPath, distanceText, boundText, outputPath] = process.argv.slice(2);
const distance = Number(distanceText), bound = Number(boundText);
if (!outputPath || !Number.isInteger(distance) || distance < 2 || distance > 9 ||
    !Number.isInteger(bound) || bound < 16 || bound > 21) {
  throw Error("expected original, explicit, manifest, distance, ambient bound and Lean destination");
}
const digest = source => createHash("sha256").update(source, "utf8").digest("hex");
const original = readFileSync(originalPath, "utf8"), explicit = readFileSync(explicitPath, "utf8");
const manifest = JSON.parse(readFileSync(manifestPath, "utf8"));
if (digest(original) !== manifest.numerical_sources.find(x => x.distance === distance).original_sha256 ||
    digest(explicit) !== manifest.targets.find(x => x.distance === distance).sha256) {
  throw Error("the source graph census differs from the checked geometry");
}
const output = materializeGrowth(original, explicit, distance, 3, 4, bound, true);
const originalName = (bound === 21 ? "GrowthDistance" : "GrowthOrder" + bound + "Distance") + distance;
const otherName = originalName.replace("Growth", "Matrix");
let text = output.source.replace("import GrowthSearch", "import CachedGrowth").replaceAll(originalName, otherName)
  .replaceAll("growthGuard programs", "matrixGrowthGuard matrixProgram")
  .replaceAll("growth_search_conclude", "matrix_growth_search_conclude")
  .replace("independent smaller programs growthWord", "independent smaller matrixProgram growthWord");
const header = "private def guard (i j k";
if (text.split(header).length !== 2) throw Error("one guard declaration was required");
text = text.replace(header, "private def matrixProgram : ℕ → ℕ → ℕ :=\n" +
  "  W402.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)\n\n" + header);
if (text.includes("growthGuard programs") || text.includes("smaller programs") ||
    !text.includes("#print axioms Erdos64BoundedCycles." + otherName + ".complete")) {
  throw Error("the concrete checker did not use the matrix address");
}
writeFileSync(outputPath, text, "utf8");
console.log(JSON.stringify({distance, bound, original_sha256: digest(output.source),
  source_sha256: digest(text), bytes: Buffer.byteLength(text), ...output.evidence}));
