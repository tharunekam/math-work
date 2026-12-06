/** Reproduce all 1,024 physical initial words against the exact original population-22 catalogue. */
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import assert from "node:assert/strict";

export function censusPrefixes(words, capacities, depth, budget) {
  const width = 45;
  const population = 22;
  const prefixCount = 2 ** depth;
  const profiles = Array(prefixCount).fill(0);
  const catalogue = new Set(words);
  for (const word of words) profiles[word % prefixCount]++;

  const lowBits = Array.from({length: width}, (_, i) => i < 32 ? 1 << i : 0);
  const highBits = Array.from({length: width}, (_, i) => i >= 32 ? 1 << (i - 32) : 0);
  const rules = lowBits.map((_, point) => {
    const result = [];
    for (let step = 1; 2 * step <= point && point + step < width; step++) {
      result.push([
        lowBits[point - 2*step] | lowBits[point - step] | lowBits[point],
        highBits[point - 2*step] | highBits[point - step] | highBits[point],
        lowBits[point + step], highBits[point + step],
      ]);
    }
    return result;
  });

  function forbiddenRow(key) {
    for (let step = 1; 3*step < depth; step++) {
      for (let start = 0; start + 3*step < depth; start++) {
        if ([0, 1, 2, 3].every(i => (key & (1 << (start + i*step))) !== 0)) return [start, step];
      }
    }
    return null;
  }

  const plan = [];
  for (let key = 0; key < prefixCount; key++) {
    const obstruction = forbiddenRow(key);
    if (obstruction) {
      assert.equal(profiles[key], 0);
      plan.push({key, obstruction, nodes: 0, profiles: 0, units: 0});
      continue;
    }
    let initialLow = 0, initialHigh = 0, found = 0, units = 0;
    for (let point = 0; point < depth; point++) {
      for (const [requiredLow, requiredHigh, omitLow, omitHigh] of rules[point]) {
        if ((key & requiredLow) === requiredLow && requiredHigh === 0) {
          initialLow |= omitLow;
          initialHigh |= omitHigh;
        }
      }
    }

    function walk(point, needed, pastLow, pastHigh, bannedLow, bannedHigh) {
      if (needed === 0) {
        const word = (pastLow >>> 0) + 2**32 * (pastHigh >>> 0);
        assert(catalogue.has(word), "new exact-population word " + word);
        found++;
        return 1;
      }
      if (point === width || capacities[width - point] < needed) return 1;
      const left = walk(point+1, needed, pastLow, pastHigh, bannedLow, bannedHigh);
      let right = 0;
      if (!(bannedLow & lowBits[point]) && !(bannedHigh & highBits[point])) {
        const nextLow = pastLow | lowBits[point];
        const nextHigh = pastHigh | highBits[point];
        let excludedLow = bannedLow, excludedHigh = bannedHigh;
        for (const [requiredLow, requiredHigh, omitLow, omitHigh] of rules[point]) {
          if ((nextLow & requiredLow) === requiredLow && (nextHigh & requiredHigh) === requiredHigh) {
            excludedLow |= omitLow;
            excludedHigh |= omitHigh;
          }
        }
        right = walk(point+1, needed-1, nextLow, nextHigh, excludedLow, excludedHigh);
      }
      const count = 1 + left + right;
      if (count > budget) {
        if (left <= budget) units++;
        if (right > 0 && right <= budget) units++;
      }
      return count;
    }

    const selected = key.toString(2).replaceAll("0", "").length;
    const nodes = walk(depth, population-selected, key, 0, initialLow, initialHigh);
    if (nodes <= budget) units++;
    assert.equal(found, profiles[key]);
    plan.push({key, initial_banned: (initialLow >>> 0) + 2**32 * (initialHigh >>> 0),
      nodes, profiles: found, units});
  }
  return plan;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const root = new URL("./", import.meta.url);
  const stream = readFileSync(new URL("population22.u64le", root));
  const plan = JSON.parse(readFileSync(new URL("population22-frontier.json", root), "utf8"));
  const capacities = JSON.parse(readFileSync(new URL("maxima-through-45.json", root), "utf8")).caps;
  assert.equal(createHash("sha256").update(stream).digest("hex"), plan.catalogue_sha256);
  assert.equal(stream.length, 265779 * 8);
  const words = Array.from({length:265779}, (_, i) => Number(stream.readBigUInt64LE(8*i)));
  const classes = censusPrefixes(words, capacities, plan.depth, plan.budget);
  assert.deepEqual(classes, plan.classes);
  process.stdout.write(JSON.stringify({classes:classes.length, profiles:plan.profiles, nodes:plan.nodes,
    ground_subtrees:plan.ground_jobs, exit_status:0}) + "\n");
}
