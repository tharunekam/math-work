import { readFileSync } from "node:fs";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";
import { proveOrbitCounts } from "./labeled-orbits.mjs";
import { countFromThreeLines } from "./marked-triples.mjs";
import { directCounts } from "./direct-small-support.mjs";

function compareCounts(orbits, anchors, directCounts) {
  const binomial = (n, s) => {
    if (s > n) return 0;
    let a = 1;
    for (let i = 1; i <= s; i++) a = a * (n - i + 1) / i;
    return a;
  };
  const small = [7,8,9].map(n => [n, directCounts(n)]);
  return orbits.map((level, i) => {
    const counts = level.byTripleQuadrupleQuintupleSupport;
    const marked = anchors.levels[i];
    if (marked.rank !== level.rank || Object.keys(marked.byProfileAndSupport).length !== Object.keys(counts).length) {
      throw new Error("stratum mismatch");
    }
    const onFullSupport = {};
    for (const [key, group] of Object.entries(counts)) {
      if (marked.byProfileAndSupport[key] !== group.labeledFamilies) throw new Error("anchor mismatch at " + key);
      const s = Number(key.split(",")[3]);
      const count = group.labeledFamilies / binomial(12, s);
      if (!Number.isSafeInteger(count)) throw new Error("support normalization at " + key);
      onFullSupport[s] = (onFullSupport[s] || 0) + count;
    }
    const directByHostSize = {};
    for (const [n, data] of small) {
      const counts = data[level.rank];
      for (let s = 0; s <= n; s++) {
        if (counts[s] !== binomial(n, s) * (onFullSupport[s] || 0)) throw new Error("direct support count");
      }
      directByHostSize[n] = counts.reduce((x, y) => x + y, 0);
    }
    return {...level, independentlyCountedCompletionsOfFixedTriple: marked.physicalCompletionsVisited,
            familiesOnExactlyTheseSites: onFullSupport, directByHostSize};
  });
}

if (process.argv.length !== 3) throw new Error("usage: node replay-labeled-census.mjs WITNESS_DIR");
const tables = [5, 6].map(rank => JSON.parse(gunzipSync(readFileSync(
  join(process.argv[2], "rank-" + rank + "-witnesses.json.gz"))).toString("utf8")));
const anchor = countFromThreeLines();
const ranks = compareCounts(proveOrbitCounts(tables), anchor, directCounts);
console.log(JSON.stringify({threeLineClasses: anchor.threeLineAnchorClasses,
                            labeledThreeLineFamilies: anchor.labeledThreeLineFamilies, ranks}, null, 2));
