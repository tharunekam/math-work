import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import { gunzipChecked, untarChecked, decodeUtf8 } from "./archive_recovery.mjs";

function sha256(data) {
  return createHash("sha256").update(data).digest("hex");
}

async function verifyNumericPhysical(data, references) {
  const caps = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];
  if (data.leaf_bits !== 11 || data.partitions.length !== 1321 || data.rows.length !== 2894) {
    throw Error("Unexpected numeric certificate domain");
  }
  const original = new Map(references.map(row => [row[0], row]));
  if (original.size !== 2894) throw Error("Duplicate reference words");
  for (const widths of data.partitions) {
    if (!widths.every(width => Number.isInteger(width) && width >= 1 && width <= 23) ||
        widths.reduce((sum, width) => sum + width, 0) !== 45) {
      throw Error("Invalid partition");
    }
  }
  function popcount(word) {
    let count = 0;
    while (word !== 0n) {
      word &= word - 1n;
      count++;
    }
    return count;
  }
  function forbidden(word) {
    let blocked = 0n;
    for (let step = 1n; step <= 29n; step++) {
      const right1 = word >> step;
      const right2 = word >> (2n * step);
      const right3 = word >> (3n * step);
      const left1 = word << step;
      const left2 = word << (2n * step);
      const left3 = word << (3n * step);
      blocked |= (right1 & right2 & right3) | (left1 & right1 & right2) |
        (left2 & left1 & right1) | (left3 & left2 & left1);
    }
    return blocked;
  }
  let nodes = 0;
  let leaves = 0;
  let maximumDepth = 0;
  let maximumLeafBudget = 0;
  const populations = {};
  const entries = [];
  const seen = new Set();
  for (let index = 0; index < data.rows.length; index++) {
    const [word, upper, program] = data.rows[index];
    if (!Number.isSafeInteger(word) || seen.has(word) || word < 0 || word >= 2 ** 45) {
      throw Error("Invalid or duplicate fixed half");
    }
    seen.add(word);
    const reference = original.get(word);
    if (!reference || reference[1] !== upper) throw Error("Reference header mismatch");
    const encoded = reference[2];
    const fixed = BigInt(word);
    const population = popcount(fixed);
    if ((population !== 23 && population !== 24) || upper !== 40 - population) {
      throw Error("Population or target mismatch");
    }
    populations[population] = (populations[population] || 0) + 1;
    for (let step = 1n; step <= 14n; step++) {
      if ((fixed & (fixed >> step) & (fixed >> (2n * step)) & (fixed >> (3n * step))) !== 0n) {
        throw Error("Fixed half contains a progression");
      }
    }
    let textCursor = 0;
    const startNodes = nodes;
    const startLeaves = leaves;
    let localDepth = 0;
    let localBudget = 0;
    function verify(code, known, excluded, depth) {
      if (depth > 64 || code === 0n || textCursor >= encoded.length) {
        throw Error("Truncated or over-depth certificate");
      }
      nodes++;
      maximumDepth = Math.max(maximumDepth, depth);
      localDepth = Math.max(localDepth, depth);
      const tag = encoded[textCursor++];
      if ((code & 1n) === 0n) {
        leaves++;
        if (tag !== "0" || textCursor >= encoded.length) throw Error("Leaf marker disagreement");
        const partitionIndex = Number((code >> 1n) & 2047n);
        const widths = data.partitions[partitionIndex];
        if (!widths) throw Error("Invalid partition reference");
        const length = encoded.charCodeAt(textCursor++) - 48;
        const referenceWidths = Array.from(encoded.slice(textCursor, textCursor + length),
          character => character.charCodeAt(0) - 48);
        textCursor += length;
        if (referenceWidths.length !== length || JSON.stringify(referenceWidths) !== JSON.stringify(widths)) {
          throw Error("Partition differs from the original tree");
        }
        const blocked = excluded | forbidden(known);
        let position = 45;
        let budget = 0;
        for (const width of widths) {
          const field = (1n << BigInt(width)) - 1n;
          const available = field & ~(blocked >> BigInt(position));
          const bound = width < caps.length ? caps[width] : width;
          budget += Math.min(bound, popcount(available));
          position += width;
        }
        if (position !== 90 || budget > upper) {
          throw Error("Leaf bound failed at word " + word + ", budget " + budget);
        }
        maximumLeafBudget = Math.max(maximumLeafBudget, budget);
        localBudget = Math.max(localBudget, budget);
        return code >> 12n;
      }
      const site = 45 + Number((code >> 1n) & 63n);
      if (site >= 90 || tag === "0" || site !== tag.charCodeAt(0) - 4) {
        throw Error("Split position disagreement");
      }
      const flag = 1n << BigInt(site);
      const omittedTail = verify(code >> 7n, known, excluded | flag, depth + 1);
      return verify(omittedTail, known | flag, excluded, depth + 1);
    }
    const tail = verify(BigInt(program), fixed, 0n, 1);
    if (tail !== 1n || textCursor !== encoded.length) throw Error("Unconsumed certificate data");
    entries.push({word,upper,nodes:nodes-startNodes,leaves:leaves-startLeaves,
      maximum_depth:localDepth,maximum_leaf_budget:localBudget});
    if (index % 64 === 63) await new Promise(resolve => setTimeout(resolve, 0));
  }
  if (nodes !== 99578 || leaves !== 51236 || maximumDepth !== 21 ||
      populations[23] !== 2892 || populations[24] !== 2) throw Error("Global census mismatch");
  return {
    cases: entries.length,
    populations,
    nodes,
    leaves,
    maximum_depth: maximumDepth,
    maximum_leaf_budget: maximumLeafBudget,
    partitions: data.partitions.length,
    all_numeric_trees_equal_original_trees: true,
    all_leaf_budgets_checked: true,
    exact_predicate: "Numeric.Entry.check with Small.intervalCaps",
    ordinary_kernel_concrete_chunks_accepted: false,
    entries,
  };
}

const [archivePath, manifestPath] = process.argv.slice(2);
if (!archivePath || !manifestPath || process.argv.length !== 4) {
  throw Error("Usage: node independent_check.mjs archive.tar.gz manifest.json");
}
const manifest = JSON.parse(readFileSync(manifestPath, "utf8"));
const archive = new Uint8Array(readFileSync(archivePath));
if (archive.length !== manifest.archive_bytes || sha256(archive) !== manifest.archive_sha256) {
  throw Error("Archive identity mismatch");
}
const files = untarChecked(gunzipChecked(archive));
if (Object.keys(files).length !== manifest.members.length) throw Error("Archive member count");
for (const member of manifest.members) {
  const data = files[member.path];
  if (!data || data.length !== member.bytes || sha256(data) !== member.sha256) {
    throw Error("Archive member mismatch at " + member.path);
  }
}
const result = await verifyNumericPhysical(
  JSON.parse(decodeUtf8(files["numeric.json"])),
  JSON.parse(decodeUtf8(files["cases.json"])));
result.archive_sha256 = sha256(archive);
result.checker_sha256 = sha256(readFileSync(fileURLToPath(import.meta.url)));
result.exit_status = 0;
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
