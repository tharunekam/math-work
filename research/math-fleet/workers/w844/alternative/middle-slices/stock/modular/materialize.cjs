"use strict";
function modulesForWindows(sources) {
  const modules = [];
  const windows = [];
  let common;
  for (const [index, source] of sources.entries()) {
    const window = index + 1;
    const prefix = "W844MiddleSlice4_" + window;
    const bodyAt = source.indexOf("section\n");
    const tailAt = source.indexOf("section\nnamespace W844Interval4_" + window + "\n");
    if (bodyAt < 0 || tailAt <= bodyAt) throw Error("Missing exact window boundary");
    const generic = source.slice(bodyAt, tailAt).replaceAll(prefix, "W844JoinedCore");
    if (common === undefined) {
      common = generic;
      const imports = source.split("\n").filter(line => line.startsWith("import ")).join("\n");
      modules.push({name: "W844JoinedCore", source: imports + "\n\n" +
        "/-! Shared signed-rank kernel. The original sieve is due to @tushargupta-hy; " +
        "the signed intervals specialize @VestigeClub's reduction of Khai-Hoan Nguyen-Dang's counterexample. -/\n\n" + generic});
    } else if (generic !== common) {
      throw Error("The two windows do not share the complete mathematical kernel");
    }
    let tail = source.slice(tailAt).replaceAll(prefix, "W844JoinedCore");
    const rows = [];
    tail = tail.replace(/private theorem delta(\d+) : (W844JoinedCore\.W844Large4\.runL (\d+) (\d+) (\d+) = \((-?\d+) : ℤ\) := by\n  rw \[← W844JoinedCore\.Joined\.run_eq \d+ \d+ \d+\]\n  set_option maxRecDepth 200000 in\n    set_option maxHeartbeats 4000000 in\n      decide \+kernel)\n\n/g,
      (_, end, term, width, blocks, start, delta) => {
        if (Number(end) !== Number(start) + Number(width) * Number(blocks) ||
            !term.includes("run_eq " + width + " " + blocks + " " + start + "]")) {
          throw Error("Invalid original arithmetic operands at " + end);
        }
        rows.push({end, width, blocks, start, delta, term});
        return "";
      });
    const expectedRows = window === 1 ? 30 : 31;
    const expectedStart = window === 1 ? 0 : 4718592;
    const expectedEnd = window === 1 ? 4718592 : 26214400;
    const expectedTotal = window === 1 ? -385654186178n : -407963511100n;
    let cursor = expectedStart, total = 0n;
    for (const row of rows) {
      if (Number(row.start) !== cursor) throw Error("Discontinuous original row");
      cursor = Number(row.end);
      total += BigInt(row.delta);
    }
    if (rows.length !== expectedRows || cursor !== expectedEnd || total !== expectedTotal) {
      throw Error("Incomplete original interval");
    }
    const partials = [];
    for (let start = 0; start < rows.length; start += 3) {
      const group = rows.slice(start, start + 3);
      const name = "W844JoinedWindow" + window + "Part" + String(1 + start / 3).padStart(2,"0");
      const lean = "import W844JoinedCore\n\nnamespace W844JoinedValues\n\n" +
        group.map(row => "theorem delta" + row.end + " : " + row.term).join("\n\n") +
        "\n\nend W844JoinedValues\n";
      modules.push({name, source: lean});
      partials.push(name);
    }
    let transported = 0;
    tail = tail.replace(/\(he := delta(\d+)\)/g, (_, end) => {
      if (!rows.some(row => row.end === end)) throw Error("Unknown original checkpoint " + end);
      transported++;
      return "(he := W844JoinedValues.delta" + end + ")";
    });
    if (transported !== rows.length || tail.split("theorem OMA.solution :").length !== 2) {
      throw Error("Incomplete transported chain");
    }
    const finalName = "W844JoinedWindow" + window;
    const finalTheorem = "W844JoinedValues.window" + window;
    modules.push({name: finalName, source: partials.map(n => "import " + n).join("\n") + "\n\n" +
      tail.replace("theorem OMA.solution :", "theorem " + finalTheorem + " :") +
      "\n#print axioms " + finalTheorem + "\n"});
    windows.push({window, originalRows: rows.length, chunks: partials,
                  numericalIntervals: rows.map(({term,...data})=>data)});
  }
  modules.push({name:"W844JoinedBoth", source:"import W844JoinedWindow1\nimport W844JoinedWindow2\n\n" +
    "namespace W844JoinedValues\n\n" +
    "theorem both : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 ∧\n" +
    "    OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 :=\n" +
    "  ⟨window1, window2⟩\n\nend W844JoinedValues\n\n#print axioms W844JoinedValues.both\n"});
  return {modules, windows, common};
}

const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
const sums = text => crypto.createHash("sha256").update(text, "utf8").digest("hex");
const spec = JSON.parse(fs.readFileSync(path.join(__dirname, "modules.json"), "utf8"));
const output = process.argv[2];
if (!output) throw Error("Usage: node materialize.cjs <output directory>");
const original = spec.sources.map(s => {
  const text = fs.readFileSync(path.join(__dirname, "..", s.file), "utf8");
  if (sums(text) !== s.sha256) throw Error("Original source changed: " + s.file);
  return text;
});
const built = modulesForWindows(original);
if (sums(built.common) !== spec.core || JSON.stringify(built.windows) !== JSON.stringify(spec.windows)) {
  throw Error("Source checkpoint rows have changed");
}
fs.mkdirSync(output, {recursive:true});
for (const [i,row] of built.modules.entries()) {
  const recorded = spec.modules[i];
  if (recorded.name !== row.name || sums(row.source) !== recorded.sha256 ||
      Buffer.byteLength(row.source, "utf8") !== recorded.bytes) throw Error("Generated source differs: " + row.name);
  fs.writeFileSync(path.join(output, row.name + ".lean"), row.source, "utf8");
}
console.log(JSON.stringify({modules: built.modules.length, numeric_rows: [30,31], kernel_source: spec.core}));
