import { readFileSync, writeFileSync } from "node:fs";
import { skylineFactory } from "./skyline.mjs";
import { replay } from "./replay.mjs";

const [inputPath, outputPath, budgetText] = process.argv.slice(2);
const budget = Number(budgetText);
if (!inputPath || !outputPath || !Number.isSafeInteger(budget) || budget <= 0) {
  throw new Error("Provide input JSON, output JSON and a positive node budget");
}
const input = JSON.parse(readFileSync(inputPath, "utf8"));
const engine = skylineFactory();
const output = { ...input, continuedAt: new Date().toISOString(), entries: [] };
for (const entry of input.entries) {
  const state = engine.resume(entry.state, budget);
  const checked = state.status === "packing" ? replay(state.tiles, state.side) : null;
  output.entries.push({ inventory: entry.inventory, state, checked });
  console.log(JSON.stringify({
    inventory: entry.inventory, status: state.status,
    nodes: state.nodes, metrics: state.metrics, checked
  }));
}
writeFileSync(outputPath, JSON.stringify(output, null, 2) + "\n");
