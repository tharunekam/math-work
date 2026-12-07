import { readFileSync, writeFileSync } from "node:fs";
import { skylineFactory } from "./skyline.mjs";
import { partitionSkylineFrontier } from "./skyline-partition.mjs";
import { replay } from "./replay.mjs";

const [inputPath, outputPath, inventoryText, choiceText, budgetText] = process.argv.slice(2);
if (!inputPath || !outputPath || inventoryText === undefined ||
    choiceText === undefined || budgetText === undefined) {
  throw new Error("Provide a frozen-frontier input, output, inventory, root choice and node budget");
}
const inventory = Number(inventoryText);
const choice = Number(choiceText);
const budget = Number(budgetText);
if (![inventory, choice, budget].every(Number.isSafeInteger) || inventory < 0 || choice < 0 || budget <= 0) {
  throw new Error("Inventory and root choice must be nonnegative integers and the budget must be positive");
}
const input = JSON.parse(readFileSync(inputPath, "utf8"));
let state;
if (input.state?.rootPartition) {
  if (input.inventory !== inventory || input.state.rootPartition.rootChoiceIndex !== choice) {
    throw new Error("Continuation identifies a different root partition");
  }
  state = input.state;
} else {
  const entry = input.entries.find(item => item.inventory === inventory);
  if (!entry) throw new Error("Unknown inventory");
  const partition = partitionSkylineFrontier(entry.state).partitions.find(item => item.rootChoiceIndex === choice);
  if (!partition) throw new Error("Root choice is outside the frozen search frontier");
  state = partition.state;
}
const engine = skylineFactory();
engine.resume(state, budget);
const checked = state.status === "packing" ? replay(state.tiles, state.side) : null;
const output = { inventory, rootChoiceIndex: choice, continuedAt: new Date().toISOString(), state, checked };
writeFileSync(outputPath, JSON.stringify(output) + "\n");
console.log(JSON.stringify({ inventory, choice, status: state.status, postPartitionNodes: state.nodes, checked }));
