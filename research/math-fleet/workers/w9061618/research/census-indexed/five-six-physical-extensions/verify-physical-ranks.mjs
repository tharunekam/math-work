import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";

function verifyRank(rank, table, previousModels) {
  const ensure = (condition, message) => {
    if (!condition) throw new Error(message);
  };
  const full = (1 << 12) - 1;
  const counts = Array.from({length: 4096}, (_, mask) => {
    let count = 0;
    for (; mask; mask &= mask - 1) count++;
    return count;
  });
  const bits = mask => Array.from({length: 12}, (_, v) => v).filter(v => mask & (1 << v));
  const image = (mask, perm) => bits(mask).reduce((out, v) => out | (1 << perm[v]), 0);
  const byValue = (a, b) => a - b;
  const rowsKey = rows => rows.join(",");
  const rowSet = rows => rowsKey([...rows].sort(byValue));
  const ids = new Map(table.models.map((rows, i) => [rowsKey(rows), i]));
  const seenModels = new Set();
  const profile = Array(6).fill(0);
  let extensions = 0, witnesses = 0, maxMultiplicity = 0;
  ensure(ids.size === table.models.length, "duplicate output row");
  if (previousModels) ensure(JSON.stringify(table.parents.map(([p]) => p)) === JSON.stringify(previousModels),
                             "different previous layer");
  for (const [p, edges] of table.parents) {
    const support = p.reduce((a, b) => a | b, 0);
    const width = 32 - Math.clz32(support);
    ensure(width <= 12 && support === (1 << width) - 1 && p.length === rank - 1 &&
           new Set(p).size === p.length, "irregular parent");
    const cost = p.reduce((a, m) => a + counts[m] * (counts[m] - 1) / 2 - 1, 0);
    const minimum = Math.max(3, ...p.map(m => counts[m]));
    const types = Array.from({length:12}, (_, v) =>
      p.reduce((out, m, i) => out | (((m >>> v) & 1) << i), 0));
    const classes = new Map();
    for (const [v, type] of types.entries()) {
      if (!classes.has(type)) classes.set(type, []);
      classes.get(type).push(v);
    }
    const tableByMask = new Map();
    for (const [mask, order] of edges) {
      ensure(!tableByMask.has(mask), "duplicate mask");
      ensure(rowSet([mask, ...p]) === rowSet(order), "row permutation");
      const childWidth = 32 - Math.clz32(support | mask);
      const childTypes = Array.from({length: childWidth}, (_, v) =>
        order.reduce((n, m, i) => n | (((m >>> v) & 1) << i), 0));
      const sortedSites = Array.from({length: childWidth}, (_, v) => v)
        .sort((i, j) => childTypes[i] - childTypes[j] || i - j);
      const rename = Array.from({length: 12}, (_, v) => v);
      sortedSites.forEach((oldSite, newSite) => {rename[oldSite] = newSite;});
      const canonical = order.map(m => image(m, rename));
      const id = ids.get(rowsKey(canonical));
      ensure(id !== undefined, "missing exact canonical child");
      seenModels.add(id);
      tableByMask.set(mask, {id, rename, count: 0});
      witnesses++;
    }
    for (let mask = 0; mask <= full; mask++) {
      const size = counts[mask];
      if (size < minimum || size > 5 || cost + size * (size - 1) / 2 - 1 > 23 ||
          p.some(m => counts[m & mask] > 1)) continue;
      const renumber = Array(12);
      for (const [type, sites] of classes) {
        const selected = sites.filter(v => mask & (1 << v));
        ensure(type === 0 || selected.length <= 1, "two old sites of one type");
        const rest = sites.filter(v => !(mask & (1 << v)));
        [...selected, ...rest].forEach((v, i) => {renumber[v] = sites[i];});
      }
      ensure(new Set(renumber).size === 12 && p.every(m => image(m, renumber) === m),
             "parent transport");
      const normalized = image(mask, renumber);
      const witness = tableByMask.get(normalized);
      ensure(witness, "unrepresented physical extension");
      const composed = renumber.map(v => witness.rename[v]);
      ensure(rowSet([mask, ...p].map(m => image(m, composed))) === rowSet(table.models[witness.id]),
             "physical incidence transport");
      witness.count++;
      profile[size]++;
      extensions++;
    }
    for (const w of tableByMask.values()) {
      ensure(w.count >= 1, "spurious original edge");
      maxMultiplicity = Math.max(maxMultiplicity, w.count);
    }
  }
  ensure(seenModels.size === ids.size, "output not reached");
  return {rank, parents: table.parents.length, models: ids.size, witnesses,
          physicalMasksTested: table.parents.length * 4096,
          legalPhysicalExtensions: extensions, countsByNewLineSize: {"3": profile[3], "4": profile[4], "5": profile[5]},
          maxPhysicalExtensionsPerWitness: maxMultiplicity};
}

if (process.argv.length !== 4) {
  throw new Error("usage: node verify-physical-ranks.mjs ORIGINAL_SOURCE_DIR WITNESS_DIR");
}
const [source, witnessDir] = process.argv.slice(2);
const temp = mkdtempSync(join(tmpdir(), "erdos19-physical-ranks-"));
try {
  execFileSync("python3", [join(source, "make-census-edges.py"),
    join(source, "w632-original-enumerate.mjs"), temp, "4", "--edges-only"]);
  let previous = JSON.parse(readFileSync(join(temp, "rank-4.json"), "utf8")).models;
  const report = [];
  const digest = bytes => createHash("sha256").update(bytes).digest("hex");
  for (const rank of [5, 6]) {
    const packed = readFileSync(join(witnessDir, "rank-" + rank + "-witnesses.json.gz"));
    const raw = gunzipSync(packed);
    const table = JSON.parse(raw.toString("utf8"));
    report.push({...verifyRank(rank, table, previous),
                 rawTableSha256: digest(raw), compressedSha256: digest(packed)});
    previous = table.models;
  }
  console.log(JSON.stringify(report, null, 2));
} finally {
  rmSync(temp, {recursive: true, force: true});
}
