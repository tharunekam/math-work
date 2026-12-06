"use strict";
// Recheck the two W114 subtree windows against the actual trimmed Lean packet.
const fs = require("node:fs");
const path = require("node:path");
const [numericalPath, prime61Path, reductionName, receiptPath, replay] = process.argv.slice(2);
if (replay && replay !== "--full") throw Error("Unknown traversal option");
if (!receiptPath) throw Error("Expected numerical directory, prime61 directory, reduction name and receipt path");
const numerical = path.resolve(numericalPath);
const {DegreeReader, numericWords} = require(path.join(numerical, "47-degree-replay.cjs"));
const {check} = require(path.join(numerical, "high47.cjs"));
const read = name => fs.readFileSync(path.join(numerical, name), "utf8");
const metadata = JSON.parse(read("47-degree-v2-cursors.json"));
const original = numericWords(read("47-degree-v2.lean"));
const groups = JSON.parse(read("47-global-cuts.json")).chunks;
const endpoints = new Map(metadata.cut_start_end.map(([id, before, after]) => [id, {before, after}]));
const plan = JSON.parse(fs.readFileSync(path.join(prime61Path, "stream-arm-cursors.json"), "utf8"));
const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);
const results = [];
for (const arm of plan.branches) {
  const relative = "proofs/" + reductionName + ".H" + arm.child + ".lean";
  const file = fs.readFileSync(path.join(prime61Path, relative));
  const packet = file.toString("utf8").split("namespace MathFleet.W114.Branch47Data")[1]
    .split("end MathFleet.W114.Branch47Data")[0].split("def packet : Packet :=")[1]
    .replaceAll("(B ", "(.branch ").replaceAll("(W 0)", "(.word 0x0)").replaceAll("(W ", "(.word ");
  const bytes = numericWords(packet);
  const reader = new DegreeReader(packet, metadata);
  [reader.bit, reader.byte, reader.index, reader.next] = arm.before;
  const jumps = new Map(arm.top_level_cuts.map(id => [groups[id].preorder, id]));
  let index = arm.preorder, direct = 0, terminal = 0;
  const taken = [];
  function visit(state, prior) {
    const id = jumps.get(index);
    if (id !== undefined) {
      const group = groups[id], record = endpoints.get(id);
      if (!same(group.state, state) || !same(reader.position(), record.before)) throw Error("Bad cut " + id);
      index += group.subtree_rows;
      [reader.bit, reader.byte, reader.index, reader.next] = record.after;
      taken.push(id);
      return;
    }
    index++;
    const witness = reader.step(state, prior);
    if (!check(state, witness)) throw Error("Original arithmetic failed at " + (index - 1));
    direct++;
    if (witness.terminal) terminal++;
    for (const child of witness.children) visit(child, witness.z);
  }
  visit(arm.state, arm.prior);
  if (index-arm.preorder !== arm.subtree_rows || direct !== arm.direct_rows ||
      !same(reader.position(), arm.after) || !same(taken, arm.top_level_cuts)) throw Error("Wrong endpoint");
  const lo = [Math.floor(arm.before[0]/8), arm.before[1]], hi = [Math.ceil(arm.after[0]/8), arm.after[1]];
  const checked = {};
  for (const [j, field] of ["cut","sparse"].entries()) {
    if (!bytes[field].subarray(lo[j], hi[j]).equals(original[field].subarray(lo[j], hi[j]))) {
      throw Error("A required original packet byte differs in " + field);
    }
    checked[field] = hi[j] - lo[j];
  }
  const [first,last] = arm.existing_cut_inclusive_range;
  for (let id=first; id<=last; id++) {
    const group = groups[id], cursor = endpoints.get(id);
    if (group.preorder < arm.preorder || group.preorder + group.subtree_rows > index ||
        cursor.before[0] < arm.before[0] || cursor.after[0] > arm.after[0] ||
        cursor.before[1] < arm.before[1] || cursor.after[1] > arm.after[1]) throw Error("External cut " + id);
  }
  if (replay === "--full") {
    const whole = new DegreeReader(packet, metadata);
    [whole.bit, whole.byte, whole.index, whole.next] = arm.before;
    const events = new Map();
    for (let id = first; id <= last; id++) {
      const group = groups[id], cursor = endpoints.get(id);
      for (const [at, p] of [[group.preorder, cursor.before],
                             [group.preorder + group.subtree_rows, cursor.after]]) {
        if (events.has(at) && !same(events.get(at), p)) throw Error("Inconsistent recorded endpoint");
        events.set(at, p);
      }
    }
    let at = arm.preorder, terminal = 0, positive = 0, visited = 0;
    function bookmark() {
      if (!events.has(at)) return;
      if (!same(whole.position(), events.get(at))) throw Error("Wrong original position at " + at);
      visited++;
    }
    const stack = [[arm.state, arm.prior]];
    while (stack.length) {
      bookmark();
      const [state, prior] = stack.pop(), witness = whole.step(state, prior);
      if (!check(state, witness)) throw Error("Arithmetic or successor failure at " + at);
      at++;
      if (witness.terminal) terminal++;
      if (state.c !== 0) positive++;
      for (let i = witness.children.length - 1; i >= 0; i--) stack.push([witness.children[i], witness.z]);
    }
    bookmark();
    const nodes = at - arm.preorder;
    if (nodes !== arm.subtree_rows || visited !== events.size || !same(whole.position(), arm.after)) {
      throw Error("The complete subtree or endpoint inventory differs");
    }
    results.push({child:arm.child, nodes, terminal, priced:nodes-terminal, positive,
                  zero:nodes-positive, all_global_positions_verified:visited, position:whole.position()});
    continue;
  }
  results.push({child:arm.child, state:arm.state, original_range:[arm.preorder,index],
    direct_verified:direct, direct_terminal:terminal, verified_top_level_jumps:taken,
    full_existing_cuts:last-first+1, exact_original_stream_bytes_checked:checked,
    end:reader.position(), bytes:file.length});
}
const receipt = {status:replay === "--full" ? "FULL_NUMERICAL_REPLAY_PASSED" : "NUMERICAL_REPLAY_PASSED", results};
fs.writeFileSync(receiptPath, JSON.stringify(receipt, null, 2) + "\n");
