#!/usr/bin/env node

import { readFileSync } from "node:fs";

function checkNetwork() {
  const width = 2048n;
  const full = (1n << width) - 1n;
  const stages = [[0n, full / 3n]];
  for (let shift = 1n; shift < width / 2n; shift *= 2n) {
    stages.push([shift, full / ((1n << (2n * shift)) + 1n)]);
  }
  const lean = readFileSync(new URL("./FrontierEvenProjection.lean", import.meta.url), "utf8");
  const sourceStages = [...lean.matchAll(/\((\d+),0x([0-9a-f]+)\)/g)].map(match =>
    [BigInt(match[1]), BigInt("0x" + match[2])]);
  if (sourceStages.length !== stages.length ||
      sourceStages.some(([d, m], i) => d !== stages[i][0] || m !== stages[i][1])) {
    throw new Error("Lean stage literals differ from the checked network");
  }
  function run(input) {
    let value = input;
    for (const [shift, mask] of stages) value = (value | (value >> shift)) & mask;
    return value;
  }
  function pull(output) {
    let mask = output;
    for (let i = stages.length - 1; i >= 0; i--) {
      const [shift, keep] = stages[i];
      const source = mask & keep;
      mask = source | (source << shift);
    }
    return mask;
  }
  for (let i = 0n; i < width; i++) {
    const expected = i % 2n === 0n ? 1n << (i / 2n) : 0n;
    if (run(1n << i) !== expected) throw new Error("singleton failed at " + i);
  }
  for (let i = 0n; i < width / 2n; i++) {
    if (pull(1n << i) !== (1n << (2n * i))) throw new Error("trace failed at " + i);
  }
  let seed = 0xe4d051n;
  for (let n = 0; n < 32; n++) {
    let input = 0n;
    for (let w = 0; w < 32; w++) {
      seed = (6364136223846793005n * seed + 1442695040888963407n) & ((1n << 64n) - 1n);
      input = (input << 64n) | seed;
    }
    let expected = 0n;
    for (let j = 0n; j < width / 2n; j++) expected |= ((input >> (2n * j)) & 1n) << j;
    if (run(input) !== expected) throw new Error("dense-input mismatch at " + n);
  }
  return {width: Number(width), stages: stages.length, lean_stage_literals_checked: sourceStages.length, singleton_inputs_checked: Number(width),
          backward_singleton_traces: Number(width / 2n), deterministic_dense_inputs: 32};
}

console.log(JSON.stringify(checkNetwork(), null, 2));
