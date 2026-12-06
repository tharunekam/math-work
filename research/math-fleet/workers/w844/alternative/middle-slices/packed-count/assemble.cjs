"use strict";
function addPacked(prepared, core, bound, shared, adapter, window=3) {
  if (![1,3].includes(window)) throw Error("Expected the first or third exact interval");
  const local = `W844MiddleSlice4_${window}`;
  const marker = `\nsection\nnamespace W844Interval4_${window}\n`;
  const begin = prepared.indexOf(marker);
  if (begin < 0 || prepared.indexOf(marker, begin + 1) !== -1) throw Error("missing checkpoint section");
  const clean = source => source.split("\n").filter(l => !l.startsWith("import ") && !l.startsWith("#print axioms ")).join("\n").trim();
  const modules = [core.slice(0,core.indexOf("example : count 1")) + "end W844.PackedCount\n", bound, shared,
    adapter.replaceAll("W844MiddlePartitions4", local)];
  if (!core.includes("example : count 1")) throw Error("missing boundary between general proof and examples");
  const oldTail = prepared.slice(begin);
  const old = local + ".Prepared.run_eq";
  if (oldTail.split(old).length !== 31) throw Error("expected all thirty original signed checkpoints");
  return prepared.slice(0,begin) + "\n" + modules.map(s => "section\n"+clean(s)+"\nend\n").join("\n")
    + oldTail.replaceAll(old, local + ".Packed.run_eq");
}
if (require.main === module) {
  const fs = require("fs"), path = require("path");
  const read = p => fs.readFileSync(path.resolve(__dirname,p),"utf8");
  const { assemblePrepared } = require("../stock/assemble_e4h3.cjs");
  const target = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1";
  const parent = read("../reductions/" + target + ".lean");
  const prepared = read("../prepared/Prepared4.lean");
  for (const window of [1,3]) {
    const name = target + ".H" + window + ".lean";
    const old = read("../../../components-partitioned/proofs/" + name);
    const input = assemblePrepared(parent,old,prepared,window);
    const result = addPacked(input.source,read("PackedCount.lean"),read("CountFilter.lean"),read("Shared.lean"),read("Packed4.lean"),window);
    if (result!==read(name)) throw Error("Packed proof differs from the reviewed construction for " + name);
    console.log(JSON.stringify({window,bytes:Buffer.byteLength(result),checkpoints:input.count}));
  }
}
