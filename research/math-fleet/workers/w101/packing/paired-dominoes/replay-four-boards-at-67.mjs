import {readFileSync} from "node:fs";
import {oddLayouts, solveAnchoredProfile, solveOddSpecial} from "./replay-one-pair-at-51.mjs";

const report = JSON.parse(readFileSync(new URL("./one-pair-at-67-dimensions.json", import.meta.url), "utf8"));
const capBySide = new Map();
for (const {tuple, maxE} of report.surviving[2]) {
  const side = tuple.at(-1);
  capBySide.set(side, Math.max(capBySide.get(side) ?? 0, maxE));
}
function inventories(side, maxCount, visit) {
  const options = report.ordinaryScales.filter(k => 2 * k <= side);
  const target = (side ** 2 - report.exceptionalArea) / 2;
  const chosen = [];
  function enumerate(position, left, slots) {
    if (!left) { visit(chosen); return; }
    if (slots === 0 || position === options.length || options[position] ** 2 > left) return;
    let bound = 0;
    for (let q = options.length - 1; q >= Math.max(position, options.length - slots); q--) bound += options[q] ** 2;
    if (bound < left) return;
    for (let i = position; i < options.length && options[i] ** 2 <= left; i++) {
      chosen.push(options[i]);
      enumerate(i + 1, left - options[i] ** 2, slots - 1);
      chosen.pop();
    }
  }
  enumerate(0, target, maxCount);
}
const method = process.argv[2] ?? "raw";
if (!["raw", "normalized"].includes(method)) throw Error("Choose raw or normalized");
for (const [side, maxCount] of [...capBySide].sort((a,b) => a[0]-b[0])) {
  const summary = {side, maxCount, tested: 0, nodes: 0, shallow: 0, deep: 0, open: []};
  inventories(side, maxCount, chosen => {
    summary.tested++;
    const budgetLevels = method === "raw" ? [5000,110000] : [2000,24000];
    for (const [level,budget] of budgetLevels.entries()) {
      if (method === "raw") {
        const result = solveOddSpecial(chosen, 17, 2 * side, side, budget);
        summary.nodes += result.nodes;
        if (!result.capped && !result.solution) { summary[level ? "deep" : "shallow"]++; return; }
      } else {
        const member = new Set(chosen);
        for (const form of [0,1]) {
          const layout = oddLayouts(17,form);
          const parts = layout.cells.filter(([tag]) => member.has(-tag)).concat(layout.special);
          parts.sort((a,b) => b[1]*b[2]-a[1]*a[2] || a[0]-b[0]);
          const result = solveAnchoredProfile(parts, side, {budget, cache: level ? 20000 : 2000});
          summary.nodes += result.nodes;
          if (!result.capped && !result.solution) { summary[level ? "deep" : "shallow"]++; return; }
        }
      }
    }
    summary.open.push([...chosen]);
  });
  console.log(JSON.stringify(summary));
}
