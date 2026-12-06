"use strict";
function secondWindow(third, original) {
  const start = 4718592;
  const stop = 26214400;
  const thirdBoundary = "section\nnamespace W844Interval4_3\n";
  const secondBoundary = "namespace W844Interval4_2\n";
  if (third.split(thirdBoundary).length !== 2 || original.split(secondBoundary).length !== 2) {
    throw Error("Missing interval namespace");
  }
  const generic = third.split(thirdBoundary)[0].replaceAll("W844MiddleSlice4_3", "W844MiddleSlice4_2")
    .replace("26,214,400 through 226,492,416", "4,718,592 through 26,214,400");
  const local = "W844MiddleSlice4_2";
  let cursor = start;
  let total = 0n;
  const rows = [];
  let proof = original.slice(original.indexOf(secondBoundary));
  const step = /^theorem m(\d+) : At (\d+) \((-?\d+)\) :=\n  W844MiddleSlice4_2\.W844Large4\.midAdvance (\d+) (\d+) \((-?\d+)\) (initialState|m\d+) \(hadd := by omega\)$/gm;
  proof = proof.replace(step, (line, label, next, accumulated, width, blocks, signed, prior) => {
    const end = Number(next);
    const delta = BigInt(signed);
    const expectedPrior = rows.length ? "m" + cursor : "initialState";
    if (label !== next || end !== cursor + Number(width) * Number(blocks) ||
        BigInt(accumulated) !== total + delta || prior !== expectedPrior) {
      throw Error("Invalid original checkpoint at " + next);
    }
    const operands = width + " " + blocks + " " + cursor;
    const numeric = "private theorem delta" + next + " : " + local +
      ".W844Large4.runL " + operands + " = (" + signed + " : ℤ) := by\n" +
      "  rw [← " + local + ".Joined.run_eq " + operands + "]\n" +
      "  set_option maxRecDepth 200000 in\n" +
      "    set_option maxHeartbeats 4000000 in\n" +
      "      decide +kernel\n\n";
    const advance = "theorem m" + next + " : At " + next + " (" + accumulated + ") :=\n" +
      "  " + local + ".W844Large4.midAdvance (A := " + cursor + ") " + width + " " + blocks +
      " (" + signed + ") " + prior + "\n    (he := delta" + next + ") (hadd := by omega)";
    rows.push({start: cursor, end, width: Number(width), blocks: Number(blocks), delta: signed});
    cursor = end;
    total += delta;
    return numeric + advance;
  });
  if (rows.length !== 31 || cursor !== stop || total !== -407963511100n ||
      !proof.includes("theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 :=")) {
    throw Error("Incomplete second interval");
  }
  return {source: generic + "section\n" + proof.trimEnd() + "\nend\n", rows};
}

if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const crypto = require("node:crypto");
  const {execFileSync} = require("node:child_process");
  const directory = __dirname;
  const spec = JSON.parse(fs.readFileSync(path.join(directory, "second-window.json"), "utf8"));
  function pinned(data) {
    const bytes = execFileSync("git", ["show", data.ref + ":" + data.source], {maxBuffer: 2 ** 20});
    if (crypto.createHash("sha256").update(bytes).digest("hex") !== data.source_sha256) {
      throw Error("Input digest does not match " + data.source);
    }
    return bytes.toString("utf8");
  }
  const generated = secondWindow(pinned(spec.stock_accepted_generic), pinned(spec.original_checkpoints));
  const target = path.join(directory, path.basename(spec.target));
  if (generated.source !== fs.readFileSync(target, "utf8") ||
      JSON.stringify(generated.rows) !== JSON.stringify(spec.rows)) {
    throw Error("Regeneration differed from the checked-in source or the 31 source checkpoints");
  }
  console.log(JSON.stringify({target: spec.target, bytes: Buffer.byteLength(generated.source, "utf8"),
                             rows: generated.rows.length}));
}
