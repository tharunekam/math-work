import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditLean } from "./audit_saturated_source.mjs";

/** Decode the colex edge rank independently from the exact numerical Lean file. */
export function auditSubset(full, distance, options = {}) {
  const ns = "Erdos64BoundedCycles.LocalDistance" + distance;
  const marker = "end " + ns + "\n";
  const start = full.indexOf("namespace " + ns + "\n");
  const end = full.indexOf(marker, start);
  if (start < 0 || end < start) throw Error("distance namespace is missing");
  const source = full.slice(start, end + marker.length);
  const bases = [...source.match(/private def bases : Array ℕ := #\[([^\]]*)\]/)[1]
    .matchAll(/0x[0-9a-f]+/g)].map(m => BigInt(m[0]));
  const literal = source.match(/private def rowBlocks : Array \(ℕ × ℕ\) := #\[([^\]]*)\]/)[1];
  const pair = /\((0x[0-9a-f]+),(0x[0-9a-f]+)\)/g;
  if (literal.replace(pair,"").replace(/[\s,]/g,"")) throw Error("non-numeric block field");
  const blocks = [...literal.matchAll(pair)].map(m => [BigInt(m[1]), BigInt(m[2])]);
  const total = Number(source.match(/local_search_conclude \(total := (\d+)\)/)[1]);
  if (blocks.length !== Math.ceil(total / 16) || bases.length !== Math.ceil(total / 32))
    throw Error("row-block count disagrees with the theorem");
  const decodedActions = full.includes("let actions := automaticActions idx pivot old seen") ||
    full.includes("let actions := ranklessActions idx pivot old seen");
  const maskActions = source.match(/private def rowActions \(i : ℕ\) : List \(Outcome × LocalWitness\) :=\n  let r := fields i\n  (automaticActions|ranklessActions|sharedClosingActions (true|false)|sharedAutomaticActions|sharedRanklessActions) i r\.pivot r\.neighborhoods r\.seen \(r\.order\+\(if r\.order < 21 then 1 else 0\)\) (0 )?r\.residual/);
  if (decodedActions === Boolean(maskActions)) throw Error("ambiguous Lean witness constructor");
  const automatic = maskActions ? maskActions[1] === "automaticActions" || maskActions[1] === "sharedAutomaticActions" || maskActions[2] === "true" :
    full.includes("let actions := automaticActions idx pivot old seen");
  const shared = Boolean(maskActions?.[1].startsWith("shared"));
  if (maskActions) {
    if (Boolean(maskActions[3]) === shared ||
        !source.includes("subsetRowFields 21 (bases[i/32]?.getD 0) (finiteRowWord block (i%16))"))
      throw Error("unexpected masked row decoder");
  } else if (!source.includes("decodeSubsetRow 21 i")) {
    throw Error("unexpected direct row decoder");
  }

  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const bitLength = x => x === 0n ? 0 : x.toString(2).length;
  const words = [];
  for (const [sizesWord, data] of blocks) {
    const lengthWidth = Number(sizesWord & 15n);
    let sizes = sizesWord >> 4n, offset = 0;
    for (let slot = 0; slot < 16 && words.length < total; slot++) {
      const length = Number(sizes & ((1n << BigInt(lengthWidth)) - 1n));
      sizes >>= BigInt(lengthWidth);
      let packed = (data >> BigInt(offset)) & ((1n << BigInt(length)) - 1n);
      offset += length;
      function take(k) {
        const part = packed & ((1n << BigInt(k)) - 1n);
        packed >>= BigInt(k);
        return part;
      }
      function unary() {
        let zeros = 0;
        while (!take(1)) if (++zeros >= 64) throw Error("unterminated graph field");
        return zeros;
      }
      const n = 21 - unary(), gamma = unary();
      const count = Number((1n << BigInt(gamma)) + take(gamma) - 1n);
      const width = n * (n - 1) / 2;
      if (n < 2 || n > 21 || count > width) throw Error("invalid graph order or rank");
      let choices = 1n;
      for (let k = 1; k <= count; k++)
        choices = choices * BigInt(width - k + 1) / BigInt(k);
      let rank = take(bitLength(choices - 1n));
      if (rank >= choices) throw Error("graph rank outside its subset interval");
      let skip = choices * BigInt(width - count) / BigInt(width);
      let remaining = count, delta = 0n;
      for (let p = width - 1; p >= 0 && remaining; p--) {
        if (skip <= rank) {
          rank -= skip;
          delta |= 1n << BigInt(p);
          skip = p ? skip * BigInt(remaining) / BigInt(p) : 0n;
          remaining--;
        } else {
          skip = p ? skip * BigInt(p - remaining) / BigInt(p) : 0n;
        }
      }
      if (rank || remaining) throw Error("unconsumed graph rank");
      const mask = (bases[words.length >> 5] & ((1n << BigInt(width)) - 1n)) ^ delta;
      const neighbors = Array.from({length:n}, () => []);
      for (let v = 1; v < n; v++) for (let u = 0; u < v; u++) {
        if ((mask >> BigInt(v*(v-1)/2 + u)) & 1n) {
          neighbors[u].push(v);
          neighbors[v].push(u);
        }
      }
      const eligible = neighbors.map((list, v) => [list,v])
        .filter(([list,v]) => list.length < (v < 2 ? 2 : 3)).map(([,v]) => v);
      if (!eligible.length) throw Error("row has no eligible pivot");
      const pivot = eligible[Number(take(bitLength(BigInt(eligible.length - 1))))];
      if (pivot === undefined) throw Error("pivot rank outside its interval");
      const extra = pivot < 2 ? 0 : 2 - neighbors[pivot].length;
      const known = new Set(neighbors[pivot]);
      for (let i = 0; i < extra; i++) {
        const v = Number(take(5));
        if (v < n) known.add(v);
        else if (v !== 31) throw Error("invalid missing-neighbor sentinel");
      }
      const seen = [...known].sort((a,b) => a - b);
      let value = BigInt(n | (pivot << 5) | (seen.length << 10));
      for (const [i,v] of seen.entries()) value |= BigInt(v) << BigInt(12 + i*5);
      const graphOffset = BigInt(13 + 5*seen.length);
      value |= mask << graphOffset;
      value |= packed << (graphOffset + BigInt(width));
      let word = "";
      while (value) { word = alphabet[Number(value & 63n)] + word; value >>= 6n; }
      words.push(word || "A");
    }
    if (sizes || (data >> BigInt(offset))) throw Error("trailing row-block data");
  }
  const banks = Array.from({length:Math.ceil(total/32)}, (_,j) => words.slice(32*j,32*j+32));
  return auditLean(source, {...options,banks,automatic,rankless:true,
    sharedLayers:shared || Boolean(options.sharedLayers)});
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , file, distance] = process.argv;
  if (!file || !distance) throw Error("usage: node audit_subset_source.mjs <file> <distance>");
  const bytes = readFileSync(file);
  const source = new TextDecoder("utf-8", {fatal:true}).decode(bytes);
  const result = auditSubset(source, Number(distance), {
    sharedLayers:process.argv.includes("--shared-layers"),
    checkMaskActions:process.argv.includes("--check-mask-actions") || process.argv.includes("--check-vertex-lists"),
    checkVertexLists:process.argv.includes("--check-vertex-lists"),
    countEdgeComparisons:process.argv.includes("--count-edge-comparisons"),
  });
  process.stdout.write(JSON.stringify({
    source_sha256: createHash("sha256").update(bytes).digest("hex"), ...result
  }, null, 2) + "\n");
}
