import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

export function fingerprint(word) {
  const degrees = Array.from({length: 8}, () => Array(13).fill(0));
  let shift = 0n;
  for (let i = 0; i < 13; i++) {
    for (let j = i + 1; j < 13; j++) {
      const colour = Number((word >> shift) & 7n);
      degrees[colour][i]++;
      degrees[colour][j]++;
      shift += 3n;
    }
  }
  return degrees.reduce((total, row) => {
    const mass = row.reduce((a, b) => a + b, 0);
    const third = row.reduce((a, b) => a + b ** 3, 0);
    return total + mass ** 2 * third;
  }, 0);
}

function records(path) {
  const [header, ...rows] = readFileSync(path, "utf8").trimEnd().split(/\r?\n/).map(line => line.split("\t"));
  return rows.map(row => Object.fromEntries(header.map((field, i) => [field, row[i]])));
}

export function check(rawTables, orbitTables) {
  const representatives = records(join(orbitTables, "representatives.tsv"));
  const lookup = new Map(representatives.map((row, index) => {
    if (Number(row.orbit) !== index) throw new Error("Nonsequential representative");
    return [fingerprint(BigInt(row.word_base8_le)), row];
  }));
  if (lookup.size !== 325 || representatives.length !== 325) throw new Error("Duplicate degree fingerprint");
  const words = [], maps = [];
  for (let i = 0; i < 5; i++) {
    words.push(...records(join(rawTables, "ten-core-" + i + ".tsv")));
    maps.push(...records(join(orbitTables, "maps-" + i + ".tsv")));
  }
  if (words.length !== 10099 || maps.length !== words.length) throw new Error("Corpus size mismatch");
  const counts = representatives.map(() => 0);
  const histogram = {};
  words.forEach((word, i) => {
    const value = fingerprint(BigInt(word.word_base8_le));
    const root = lookup.get(value);
    if (!root || Number(maps[i].word_index) !== i || maps[i].orbit !== root.orbit) {
      throw new Error("Independent degree fingerprint disagrees at word " + i);
    }
    counts[Number(root.orbit)]++;
    histogram[root.rare] = (histogram[root.rare] || 0) + 1;
  });
  for (const [i, row] of representatives.entries()) {
    if (counts[i] !== Number(row.count)) throw new Error("Orbit size mismatch at index " + i);
  }
  const values = [...lookup.keys()];
  return {input_words: words.length, distinct_fingerprints: lookup.size, full_edge_tables: words.length,
    decoded_directly_without_permutations: words.length, agreement_with_independent_bijections: words.length,
    minimum_fingerprint: Math.min(...values), maximum_fingerprint: Math.max(...values),
    word_counts_by_rare_labels: histogram};
}

if (process.argv[1] && process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 4) throw new Error("Usage: node check-thirteen-fingerprints.mjs WORD_TABLES ORBIT_TABLES");
  process.stdout.write(JSON.stringify(check(process.argv[2], process.argv[3]), null, 2) + "\n");
}
