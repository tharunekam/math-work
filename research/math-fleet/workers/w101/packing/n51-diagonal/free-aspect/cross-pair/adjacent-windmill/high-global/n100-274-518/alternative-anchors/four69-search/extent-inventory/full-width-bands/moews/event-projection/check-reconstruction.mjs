import assert from "node:assert/strict";
import fs from "node:fs";
import {execFileSync} from "node:child_process";
import {projectionFromBand, recoverCoordinates, raster} from "./recover-coordinates.mjs";

const expected = JSON.parse(fs.readFileSync(new URL("reconstruction-controls.json", import.meta.url),"utf8"));
const rows = [];
for (const source of expected.sources) {
  const actual = execFileSync("git", ["rev-parse", source.commit + ":" + source.path], {encoding:"utf8"}).trim();
  assert.equal(actual, source.blob);
  const data = JSON.parse(execFileSync("git", ["cat-file","blob",source.blob], {encoding:"utf8",maxBuffer:32*1024*1024}));
  for (const band of source.field ? data[source.field] : data) {
    const {input,trail} = projectionFromBand(band);
    const solution = recoverCoordinates(input, trail, 2000000);
    assert.equal(solution.status, "realized");
    const cells = raster(input.width,input.height,input.labels,solution.tiles);
    rows.push([band.owner,band.mask,band.height,solution.nodes,cells]);
  }
}
assert.deepEqual(rows,expected.rows);
console.log(rows.length, "realized physical bands;", rows.reduce((s,r)=>s+r[4],0), "rasterized cells");
