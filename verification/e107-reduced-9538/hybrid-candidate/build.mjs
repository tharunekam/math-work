import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const proof = "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean";
const source = readFileSync(resolve(here, "../final-candidate", proof), "utf8");
const compact = readFileSync(resolve(here, "CompactParents.lean.inc"), "utf8");
const digest = text => createHash("sha256").update(text).digest("hex");
if (digest(source) !== "aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222") {
  throw Error("Unexpected frozen base source");
}

function replaceOnce(text, before, after) {
  if (text.split(before).length !== 2) throw Error("Expected one matching source span");
  return text.replace(before, () => after);
}

function makeHybrid(source, compact) {
  const originalPredicate = [
    "private def complete (i : Fin 990) : Prop :=",
    "  caseResult selectedBase selectedRaw (unitsAt i.val) (OMA.E107ReachChoices.branchLiterals i.val) = empty",
  ].join("\n");
  const replacement = [
    compact.trimEnd(), "",
    "private def hybridTrace (i : Fin 990) : List Step :=",
    "  match compactParents i.val with",
    "  | [] => reconstructed selectedRaw (unitsAt i.val) (OMA.E107ReachChoices.branchLiterals i.val)",
    "  | j :: js => [⟨j, js, empty⟩]", "",
    "private def complete (i : Fin 990) : Prop :=",
    "  let db := caseDB selectedBase (unitsAt i.val)",
    "  let ss := hybridTrace i",
    "  readClause (replay db ss) (db.size + ss.length - 1) = empty",
  ].join("\n");
  const originalUse = [
    "  have invalid := case_unsat (v := valuation h) selectedBase selectedRaw (unitsAt i.val)",
    "    (OMA.E107ReachChoices.branchLiterals i.val) (allCases i)",
  ].join("\n");
  const hybridUse = [
    "  have invalid := refute (v := valuation h) (caseDB selectedBase (unitsAt i.val)) (hybridTrace i)",
    "    ((caseDB selectedBase (unitsAt i.val)).size + (hybridTrace i).length - 1) (allCases i)",
  ].join("\n");
  return replaceOnce(replaceOnce(source, originalPredicate, replacement), originalUse, hybridUse);
}

const candidate = makeHybrid(source, compact);
const size = Buffer.byteLength(candidate);
if (size > 524288) throw Error("Source cap exceeded: " + size);
const output = resolve(here, proof);
if (process.argv.includes("--write")) writeFileSync(output, candidate);
if (readFileSync(output, "utf8") !== candidate) throw Error("Committed proof differs from reconstruction");
console.log(JSON.stringify({sourceBytes: size, sha256: digest(candidate), bytesBelowCap: 524288 - size}));
