import {createHash} from "node:crypto";
import {createReadStream, closeSync, openSync, writeFileSync} from "node:fs";
import {dirname, join} from "node:path";
import {createInterface} from "node:readline";
import {compressCertificate, geometricRows} from "./compress_duals.mjs";

const [input, output, populationText] = process.argv.slice(2);
const population = Number(populationText);
if (!input || !output || ![21, 22].includes(population)) {
  throw Error("usage: node compress_catalogue.mjs INPUT OUTPUT POPULATION");
}
const rows = geometricRows();
const records = createInterface({input: createReadStream(input), crlfDelay: Infinity});
const destination = openSync(output, "wx");
const hash = createHash("sha256");
const statistics = {
  profiles: 0, original_nodes: 0, original_leaves: 0,
  nodes: 0, leaves: 0, fallback_counts: {}, fallback_examples: [],
};
let previous = -1;

function measure(tree) {
  if (tree[0] !== "s") return {nodes: 1, leaves: 1};
  const left = measure(tree[2]);
  const right = measure(tree[3]);
  return {nodes: 1 + left.nodes + right.nodes, leaves: left.leaves + right.leaves};
}

try {
  for await (const line of records) {
    const [mask, tree] = JSON.parse(line);
    if (!(mask > previous)) throw Error("prefixes are not strictly increasing");
    previous = mask;
    const original = measure(tree);
    statistics.original_nodes += original.nodes;
    statistics.original_leaves += original.leaves;
    let compressed;
    try {
      compressed = compressCertificate(rows, mask, tree, population);
    } catch (error) {
      if (!["simplex pivot limit", "unexpected unbounded relaxation"].includes(error.message)) {
        throw error;
      }
      compressed = tree;
      statistics.fallback_counts[error.message] =
        (statistics.fallback_counts[error.message] ?? 0) + 1;
      if (statistics.fallback_examples.length < 20) {
        statistics.fallback_examples.push({mask, reason: error.message});
      }
    }
    const reduced = measure(compressed);
    statistics.nodes += reduced.nodes;
    statistics.leaves += reduced.leaves;
    const encoded = JSON.stringify([mask, compressed]) + "\n";
    writeFileSync(destination, encoded);
    hash.update(encoded);
    statistics.profiles++;
    if (statistics.profiles % 1000 === 0) {
      console.log(JSON.stringify({
        profiles: statistics.profiles,
        original_leaves: statistics.original_leaves,
        compressed_leaves: statistics.leaves,
      }));
    }
  }
} finally {
  closeSync(destination);
  records.close();
}
if (statistics.profiles === 0) throw Error("empty proof range");
if (statistics.nodes !== 2 * statistics.leaves - statistics.profiles) {
  throw Error("invalid binary-tree census");
}
statistics.compressed_sha256 = hash.digest("hex");
writeFileSync(join(dirname(output), "compression-stats.json"),
  JSON.stringify(statistics, null, 2) + "\n");
console.log(JSON.stringify(statistics));
