import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { physicalAdj, blocks } from '../capacity-price-cones/generate-price-forest.mjs';
import { clipPoly } from './replay-positive-cones.mjs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const source = read('physical-regions.json');
const physical = { sites: source.sites, vertices: source.rays };
const graph = physicalAdj();
const region = blocks(physical, graph);
for (const flag of [2, 34]) {
  const owner = 668;
  const rows = region.owner(owner).concat(
    region.choices(owner, 1, 10).map(([mask, row]) => mask & flag ? row : row.map(x => -x)),
    region.fail(owner, flag)
  );
  const canonical = clipPoly(physical, region.base, rows, 4000).vertices;
  const independent = read('sharp-joins-' + flag + '.json').extremeRays;
  const keys = points => points.map(p => p.join(',')).sort();
  assert.deepEqual(keys(canonical), keys(independent));
  console.log(JSON.stringify({ flag, exactPrimitiveRays: canonical.length }));
}
