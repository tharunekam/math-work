import assert from "node:assert/strict";
import {
  createHash
} from "node:crypto";
import {
  targets,
  totalsFor,
  pairCount,
  internalGaps
} from "./model.mjs";
import {
  generate
} from "./generate.mjs";
import {
  verifyGraph
} from "../../bounded-nine-model.mjs";

// This formula selects the targets claimed by a graph. Every selected claim is
// independently verified below by assigning colors to actual edges and attachments.
function proposedAvoidances(total, a, b, d, code) {
  const modes = Array.from({
    length: 9
  }, (_, i) => Math.floor(code / 3 ** i) % 3);
  const role = (mode, n) => mode === 2 ? n : mode === 1 && n > 0 ? 1 : 0;
  const seen = new Uint8Array(total + 1);
  for (let x = 0; x <= a; x++)
    for (let y = 0; y <= b; y++)
      for (let z = 0; z <= d; z++) {
        const count = 1 + role(modes[0], x * (x - 1) / 2) + role(modes[1], x) +
          role(modes[2], y * (y - 1) / 2) + role(modes[3], y) +
          role(modes[4], z * (z - 1) / 2) + role(modes[5], z) +
          role(modes[6], x * y) + role(modes[7], x * z) + role(modes[8], y * z);
        assert.ok(count <= total);
        seen[count] = 1;
      }
  return seen;
}

export function verify(rows = generate().rows) {
  const digest = x => createHash("sha256").update(JSON.stringify(x)).digest("hex");
  assert.equal(digest(targets), "bb88f618ac1175fded69149d99c88ed9c19698770366cfa6ca380d408f3a23f9");
  assert.equal(digest(rows), "9c737c83019972d5a6cc632790445bb0c8ab6afd9d28bfd1f295204247144633");
  const words = Math.ceil(targets.length / 32),
    remaining = new Uint32Array(8004 * words);
  for (let i = 0; i < targets.length; i++)
    for (const c of totalsFor(targets[i]))
      remaining[c * words + (i >> 5)] |= 1 << (i & 31);
  let graphs = 0,
    edges = 0,
    patterns = 0,
    covered = 0,
    maxAnchors = 0;
  for (const row of rows) {
    const [c] = row,
      seen = proposedAvoidances(...row),
      claimed = [],
      indices = [];
    for (let i = 0; i < targets.length; i++) {
      const index = c * words + (i >> 5),
        bit = 1 << (i & 31);
      if ((remaining[index] & bit) && !seen[targets[i]]) {
        claimed.push(targets[i]);
        indices.push([index, bit]);
      }
    }
    const literal = verifyGraph(claimed, ...row);
    graphs++;
    edges += literal.edges;
    patterns += literal.patterns;
    maxAnchors = Math.max(maxAnchors, literal.order);
    for (const [index, bit] of indices) {
      remaining[index] &= ~bit;
      covered++;
    }
  }
  assert.ok(!remaining.some(x => x !== 0));
  assert.equal(covered, pairCount);
  assert.deepEqual([graphs, edges, patterns, maxAnchors], [9245, 77700452, 20790075, 279]);
  return {
    status: "COMPLETE_LITERAL_REPLAY",
    nativeLean: "pending",
    targets: targets.length,
    internalGaps: internalGaps.length,
    requiredPairs: pairCount,
    covered,
    graphs,
    edges,
    patterns,
    maxAnchors,
    phasePairCounts: [78250, 427, 9],
    templatesSha256: digest(rows),
    targetListSha256: digest(targets)
  };
}

if (import.meta.url === new URL(process.argv[1], "file:").href)
  console.log(JSON.stringify(verify(), null, 2));
