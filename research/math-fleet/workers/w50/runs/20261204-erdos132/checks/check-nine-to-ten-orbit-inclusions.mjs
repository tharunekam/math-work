import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fingerprint } from "./check-thirteen-fingerprints.mjs";

function rows(path) {
  const [head, ...lines] = readFileSync(path, "utf8").trimEnd().split(/\r?\n/).map(line => line.split("\t"));
  return lines.map(line => Object.fromEntries(head.map((k, i) => [k, line[i]])));
}

function colour(word, i, j) {
  if (i > j) [i, j] = [j, i];
  const slot = i * (25 - i) / 2 + j - i - 1;
  return Number((word >> BigInt(3 * slot)) & 7n);
}

const [cutFile, orbitDirectory] = process.argv.slice(2);
if (!cutFile || !orbitDirectory) throw new Error("Pass the original thirteen-nine-explicit-ten-cores TSV and the orbit directory");
const cuts = rows(cutFile);
const roots = rows(join(orbitDirectory, "representatives.tsv"));
const certificates = rows(join(orbitDirectory, "nine-core-to-ten-core.tsv"));
if (cuts.length !== 1129 || certificates.length !== 1129 || roots.length !== 325) throw new Error("Input population mismatch");
const seen = new Set(), histogram = {}, classHistogram = {};
let tested = 0;
certificates.forEach((cert, index) => {
  const root = roots[Number(cert.ten_core_orbit)];
  if (Number(cert.cut_index) !== index || cert.ten_core_orbit !== root.orbit) throw new Error("Invalid index");
  const a = BigInt(root.word_base8_le), b = BigInt(cuts[index].word_base8_le);
  if (fingerprint(a) !== fingerprint(b)) throw new Error("Wrong degree fingerprint");
  const sites = [...cert.from_representative_sites].map(v => parseInt(v, 16));
  const palette = [...cert.from_representative_colours].map(Number);
  if ([...sites].sort((x,y) => x-y).join() !== Array.from({length:13},(_,i) => i).join() ||
      [...palette].sort((x,y) => x-y).join() !== Array.from({length:palette.length},(_,i) => i).join()) {
    throw new Error("Invalid permutation");
  }
  for (let i = 0; i < 13; i++) for (let j = i + 1; j < 13; j++) {
    if (palette[colour(a,i,j)] !== colour(b,sites[i],sites[j])) throw new Error("Edge mismatch at row " + index);
    tested++;
  }
  seen.add(root.orbit);
  histogram[root.rare] = (histogram[root.rare] || 0) + 1;
});
for (const orbit of seen) {
  const rare = roots[Number(orbit)].rare;
  classHistogram[rare] = (classHistogram[rare] || 0) + 1;
}
const result = {nine_core_words: cuts.length, ten_core_representatives_hit: seen.size, checked_unordered_edges: tested,
  words_by_rare_labels: histogram, isomorphism_classes_by_rare_labels: classHistogram};
if (seen.size !== 86 || tested !== 88062) throw new Error("Unexpected coverage");
console.log(JSON.stringify(result, null, 2));
