import { symbolicStrip } from './binary-strip.mjs';
import { productRecords, verifyProduct } from './strip-product.mjs';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

export function measure(width) {
  const diagram = symbolicStrip(width);
  const transitions = [];
  let root = diagram.all;
  let explicit = 0n;
  while (true) {
    const next = diagram.step(root, 1);
    transitions.push([root, next, 1]);
    explicit += 2n * diagram.count(root);
    if (next === root) break;
    root = next;
  }
  const proof = productRecords(diagram, width, transitions);
  verifyProduct(diagram, width, transitions, proof);
  return {
    width, black_images: transitions.length, language_nodes: diagram.nodes(),
    product_facts: proof.intern, explicit_exterior_checks: String(explicit),
    facts_by_depth: proof.levels.map(level => level.length)
  };
}

const recorded = JSON.parse(readFileSync(new URL('./strip-product-scaling.json', import.meta.url)));
assert.deepEqual(recorded.runs.map(run => measure(run.width)), recorded.runs);
console.log(JSON.stringify(recorded.runs, null, 2));
