import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";

/** Recover the original indexed table values from the literal packed Lean definitions. */
export function restoreTables(full, distance) {
  const namespace = "Erdos64BoundedCycles.LocalDistance" + distance;
  const start = full.indexOf("namespace " + namespace + "\n");
  const marker = "end " + namespace + "\n";
  const stop = full.indexOf(marker, start);
  if (start < 0 || stop < start) throw Error("missing numerical namespace");
  let source = full.slice(start, stop + marker.length);
  const total = Number(source.match(/local_search_conclude \(total := (\d+)\)/)?.[1]);
  if (!Number.isInteger(total) || total < 1) throw Error("missing finite row count");
  function literal(name) {
    const pattern = new RegExp("private def " + name + " : ℕ := (0x[0-9a-f]+)\\n");
    const match = source.match(pattern);
    if (!match) throw Error("missing literal packed bank " + name);
    return BigInt(match[1]);
  }
  const sizes = literal("blockSizes");
  const offsets = literal("blockOffsets");
  const data = literal("blockData");
  const baseData = literal("baseData");
  const offsetMatch = source.match(/let first := \(blockOffsets >>> \((\d+)\*i\)\) % (0x[0-9a-f]+)/);
  const sizeMatch = source.match(/\(\(blockSizes >>> \((\d+)\*i\)\) % (0x[0-9a-f]+)/);
  const baseMatch = source.match(/\(baseData >>> \((\d+)\*i\)\) % (0x[0-9a-f]+)/);
  if (!offsetMatch || !sizeMatch || !baseMatch) throw Error("missing packed accessor");
  const widths = [offsetMatch, sizeMatch, baseMatch].map(match => Number(match[1]));
  for (const [index, match] of [offsetMatch, sizeMatch, baseMatch].entries()) {
    if (widths[index] < 1 || BigInt(match[2]) !== (1n << BigInt(widths[index])))
      throw Error("invalid packed field modulus");
  }
  const [offsetWidth, sizeWidth, baseWidth] = widths;
  const expectedAccessor =
    "private def rowBlock (i : ℕ) : ℕ × ℕ :=\n" +
    "  let first := (blockOffsets >>> (" + offsetWidth + "*i)) % " + offsetMatch[2] + "\n" +
    "  let next := (blockOffsets >>> (" + offsetWidth + "*(i+1))) % " + offsetMatch[2] + "\n" +
    "  ((blockSizes >>> (" + sizeWidth + "*i)) % " + sizeMatch[2] + ",\n" +
    "    (blockData >>> first) % (2^(next-first)))";
  if (!source.includes(expectedAccessor)) throw Error("unexpected packed row accessor");
  const expectedBase = "private def base (i : ℕ) : ℕ :=\n" +
    "  (baseData >>> (" + baseWidth + "*i)) % " + baseMatch[2];
  if (!source.includes(expectedBase)) throw Error("unexpected packed base accessor");
  const slot = (word, width, index) =>
    (word >> BigInt(width * index)) & ((1n << BigInt(width)) - 1n);
  const blockCount = Math.ceil(total / 16);
  const baseCount = Math.ceil(total / 32);
  const positions = Array.from({ length: blockCount + 1 },
    (_, index) => slot(offsets, offsetWidth, index));
  if (positions[0] !== 0n) throw Error("packed data begins outside the first bit");
  const blocks = [];
  for (let index = 0; index < blockCount; index++) {
    const width = positions[index + 1] - positions[index];
    if (width < 1n) throw Error("packed offsets are not strictly increasing");
    const word = (data >> positions[index]) & ((1n << width) - 1n);
    blocks.push([slot(sizes, sizeWidth, index), word]);
  }
  if ((data >> positions.at(-1)) ||
      (sizes >> BigInt(sizeWidth * blockCount)) ||
      (offsets >> BigInt(offsetWidth * (blockCount + 1))) ||
      (baseData >> BigInt(baseWidth * baseCount)))
    throw Error("unconsumed packed bank data");
  const bases = Array.from({ length: baseCount }, (_, index) => slot(baseData, baseWidth, index));
  const hex = value => "0x" + value.toString(16);
  const restored = "private def rowBlocks : Array (ℕ × ℕ) := #[\n  " +
    blocks.map(([lengths, word]) => "(" + hex(lengths) + "," + hex(word) + ")").join(",\n  ") +
    "]\n\nprivate def bases : Array ℕ := #[\n  " + bases.map(hex).join(",\n  ") + "]\n\n";
  const tableStart = source.indexOf("private def blockSizes ");
  const fields = source.indexOf("private def fields ");
  if (tableStart < 0 || fields < tableStart) throw Error("missing packed-table boundary");
  source = source.slice(0, tableStart) + restored + source.slice(fields);
  const access = "  let block := rowBlock (i/16)\n" +
    "  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))";
  if (!source.includes(access)) throw Error("unexpected packed fields");
  source = source.replace(access, "  let block := rowBlocks[i/16]?.getD (0,0)\n" +
    "  subsetRowFields 21 (bases[i/32]?.getD 0) (finiteRowWord block (i%16))");
  return {
    source: full.slice(0, start) + source + full.slice(stop + marker.length),
    tables: { blocks: blockCount, bases: baseCount, data_bits: Number(positions.at(-1)) },
  };
}

export function auditPacked(source, distance) {
  const restored = restoreTables(source, distance);
  return {
    ...auditSubset(restored.source, distance, { checkMaskActions: true }),
    packed_tables: restored.tables,
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , file, distance] = process.argv;
  if (!file || !distance) throw Error("usage: node audit_packed_source.mjs <file> <distance>");
  const bytes = readFileSync(file);
  const source = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  process.stdout.write(JSON.stringify({
    source_sha256: createHash("sha256").update(bytes).digest("hex"),
    ...auditPacked(source, Number(distance)),
  }, null, 2) + "\n");
}
