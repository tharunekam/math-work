"use strict";

function widen(whole, intervalData, maximumSegments) {
  function replaceOne(s, from, to) {
    if (s.split(from).length !== 2) throw Error("Unexpected source occurrence: " + from);
    return s.replace(from, () => to);
  }
  const cutByIndex = new Map(
    [...whole.matchAll(/:= certifyBlock (\d+) (\d+) (\d+) (\d+) r(\d+) ok(\d+) \(by decide\)/g)]
      .map(m => [Number(m[5]), Number(m[3])]));
  if (cutByIndex.size !== intervalData.segments.length) throw Error("Incomplete compact cuts");
  const groups = [];
  const index = new Map();
  for (const segment of intervalData.segments) {
    const cut = cutByIndex.get(segment.index);
    let group = groups.at(-1);
    if (!group || group.cut !== cut || group.segments.length === maximumSegments) {
      group = {index: groups.length, A: segment.A, S: 0, cut, start: segment.start, segments: [], rows: []};
      groups.push(group);
    }
    if (segment.A !== group.A + group.S) throw Error("Separated segments");
    index.set(segment.index, [group.index, group.S]);
    group.segments.push(segment.index);
    for (const [o, count] of segment.rows) group.rows.push([group.S + o, count]);
    group.S += segment.S;
    group.stop = segment.stop;
  }
  function checkGroup(group) {
    let old = 0;
    for (const [o] of group.rows) {
      if (o <= old || o - old > 524286) throw Error("Uncertified popcount interval");
      old = o;
    }
    if (old !== group.S) throw Error("Missing terminal row");
    if (group.cut !== 24301 && !(group.cut <= 24301 && 24301 <= 2 * group.A + 1
        && 2 * (group.A + group.S) < group.cut ** 2)) throw Error("Too few primes");
  }
  groups.forEach(checkGroup);
  const firstGeneric = whole.indexOf("theorem step {A S o t");
  const afterGeneric = whole.indexOf("/-- A physical prime-count query", firstGeneric);
  const firstSeal = whole.indexOf("theorem certifyBlock (A S k c");
  const afterSeal = whole.indexOf("set_option maxRecDepth", firstSeal);
  let generic = whole.slice(firstGeneric, afterGeneric);
  generic = replaceOne(generic, "(cap : S ≤ 524286) (hot", "(cap : t-o ≤ 524286) (hot");
  generic = replaceOne(generic, "(Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) (le_refl _)",
    "(Nat.mod_lt _ (Nat.two_pow_pos _)) cap (le_refl _)");
  generic = replaceOne(generic, "o ≤ t ∧ t ≤ S ∧ c +", "o ≤ t ∧ t ≤ S ∧ t-o ≤ 524286 ∧ c +");
  generic = replaceOne(generic, "(cap : S ≤ 524286) {o c", "{o c");
  generic = replaceOne(generic, "⟨⟨hot, ht, hc⟩, tail⟩", "⟨⟨hot, ht, cap, hc⟩, tail⟩");
  let certifyBlock = whole.slice(firstSeal, afterSeal);
  certifyBlock = replaceOne(certifyBlock, "3 ≤ k ∧ k ≤ 31111 ∧ S ≤ 524286 ∧", "3 ≤ k ∧");
  certifyBlock = replaceOne(certifyBlock,
    "verify_correct (o := 0) (c := c) primes bounds.1 bounds.2.2.2\n    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok",
    "verify_correct (A := A) (S := S) (k := k) (Y := 24301) (o := 0) (c := c)\n    primes bounds.1 bounds.2 rows (by simpa only [Nat.add_zero] using start) ok");
  const opt = "set_option maxRecDepth 250000 in\n", blocks = [];
  for (const g of groups) {
    const i = g.index, prev = i ? "e" + (i-1) : "initial";
    const pairs = g.rows.map(([o,c]) => "(" + o + "," + c + ")").join(",");
    blocks.push("def r" + i + " : List (ℕ × ℕ) := [" + pairs + "]",
      opt + "theorem b" + i + " : Good " + g.A + " r" + i + " := certifyBlock " +
      [g.A, g.S, g.cut, g.start, "r" + i, "ok" + g.cut, "(by decide)", prev, "(by decide +kernel)"].join(" "),
      opt + "theorem e" + i + " : F " + (g.A + g.S) + " = " + g.stop + " := b" + i + " (" + g.S + "," + g.stop + ") (by decide)", "");
  }
  const beforeBlocks = whole.indexOf("def r0 : List (ℕ × ℕ)"); 
  const afterBlocks = whole.indexOf(opt + "theorem q16_1 :");
  if (!(firstGeneric < afterGeneric && afterGeneric < firstSeal && firstSeal < afterSeal
      && afterSeal < beforeBlocks && beforeBlocks < afterBlocks)) throw Error("Unexpected source layout");
  let count = 0;
  const tail = whole.slice(afterBlocks).replace(/\(b(\d+) \((\d+),(\d+)\) \(by decide\)\)/g,
    (_, old, o, c) => {
      const [i, delta] = index.get(Number(old));
      const updated = Number(o) + delta;
      if (!groups[i].rows.some(([x, v]) => x === updated && v === Number(c))) throw Error("Missing named strict rank");
      count++;
      return "(b" + i + " (" + updated + "," + c + ") (by decide))";
    });
  if (count !== 817) throw Error("Not all 817 exact rank theorems were preserved");
  const source = whole.slice(0, firstGeneric) + generic + whole.slice(afterGeneric, firstSeal)
    + certifyBlock + whole.slice(afterSeal, beforeBlocks) + blocks.join("\n") + "\n" + tail;
  const privateModule = "import CompactBands\n\n/-!\n# Bounded differences in a wider prime-sieve segment\n\n"
    + "Each adjacent interval has at most 524,286 odd positions. The Common sieve\n"
    + "for all these bounded differences can be wider. This reuses the exact sieve\n"
    + "and bit counter of @tushargupta-hy, and the W854 simultaneous rank lemma.\n-/\n\n"
    + "namespace ForwardRanks854.Wide\nopen H2Masks H2SegT H1P2E\n\n" + generic
    + "end ForwardRanks854.Wide\n\nnamespace ForwardRanks854.Table\nopen H2Masks H2SegT\n\n"
    + certifyBlock.replace("theorem certifyBlock ", "theorem wideSeal ").replace("(ok : verify ", "(ok : Wide.verify ")
      .replace("  verify_correct (A := A)", "  Wide.verify_correct (A := A)")
    + "end ForwardRanks854.Table\n\n#print axioms ForwardRanks854.Wide.step\n"
    + "#print axioms ForwardRanks854.Wide.verify_correct\n#print axioms ForwardRanks854.Table.wideSeal\n";
  return {groups, source, privateModule: privateModule.replace("The Common sieve", "The common sieve")};
}

module.exports = {widen};

if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const id = "OeisA247824.conjecture_2.R2.H2.R1.H1";
  const base = path.join(__dirname, "..");
  const compact = fs.readFileSync(path.join(base, "compact", id + ".lean"), "utf8");
  const data = JSON.parse(fs.readFileSync(path.join(base, "intervals.json"), "utf8"));
  const candidate = widen(compact, data, 4);
  fs.writeFileSync(path.join(__dirname, id + ".lean"), candidate.source);
  fs.writeFileSync(path.join(__dirname, "WideRanks.lean"), candidate.privateModule);
}
