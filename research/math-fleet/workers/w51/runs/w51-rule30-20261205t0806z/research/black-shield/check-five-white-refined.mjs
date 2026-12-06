import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {symbolicStrip} from './binary-strip.mjs';
import {fiveSuffixes, screen} from './five-suffix-screen.mjs';
import {repeatRange, recurrentGraph} from './five-cycle-range.mjs';

const read = async name => JSON.parse(await readFile(new URL(name, import.meta.url), 'utf8'));
const expected = await read('five-white-refined.json');
const table = (await read('strip-template-plan.json')).thresholds;
let remaining = fiveSuffixes(table);
assert.equal(remaining.length, expected.rotated_suffixes);
for (const stage of expected.stages) {
  const next = screen(stage.width, remaining, expected.period_bound, symbolicStrip);
  assert.deepEqual(next.stats, stage);
  remaining = next.unresolved.map(word => word.slice(1));
}
const diagram = symbolicStrip(27);
const thresholds = repeatRange(27, remaining, 138, 141, 4, diagram);
assert.deepEqual(thresholds, expected.short_ranges);
const last = new Map();
for (const item of thresholds) last.set(item.gaps.slice(1).join(','), item);
assert.equal(last.size, remaining.length);
for (const item of last.values()) assert.ok(item.cycles === 1 && item.value >= 0);
const open = thresholds.filter(item => item.value < 0);
const graphs = open.map(item => recurrentGraph(27, item.gaps, diagram));
assert.deepEqual(graphs, expected.actual_phase_graphs);
for (const graph of graphs) {
  assert.equal(graph.rank_edges.strict + graph.rank_edges.equal, graph.phase_edges);
  for (const white of graph.white_observations) assert.equal(white.mixed.length, 0);
}
const witness = await read('five-white-strip-loop.json');
let row = witness.initial;
const bits = [];
for (let t = 0; t < witness.period; t++) {
  bits.push(row & 1);
  const state = Array.from({length: witness.width}, (_, i) => (row >>> i) & 1);
  let next = 0;
  for (let j = 0; j < state.length; j++) {
    const l = j ? state[j - 1] : Number(witness.center[t % witness.center_period]);
    const r = j + 1 < state.length ? state[j + 1] : Number(witness.exterior[t]);
    next += (l ^ (state[j] | r)) * 2 ** j;
  }
  row = next;
}
assert.equal(row, witness.initial);
const misses = bits.map((b, t) => witness.center[t % witness.center_period] === '0' &&
  bits[(t + witness.center_period) % witness.period] !== b ? t : -1).filter(t => t >= 0);
assert.deepEqual(misses, witness.white_phase_disagreements);
console.log(JSON.stringify({period_bound:expected.period_bound, suffixes:expected.rotated_suffixes,
  checked_graph_edges:graphs.reduce((sum, g) => sum + g.phase_edges, 0),
  witness_period:witness.period, white_phase_disagreements:misses}));
