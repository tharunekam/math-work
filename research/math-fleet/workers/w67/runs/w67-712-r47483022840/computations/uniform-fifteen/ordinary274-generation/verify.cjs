'use strict';

const assert = require('node:assert/strict');
const {execFileSync} = require('node:child_process');
const {createHash} = require('node:crypto');
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const {gunzipSync} = require('node:zlib');

function data(name) {
  return readFileSync(join(__dirname, name));
}
function rerun(program) {
  const output = execFileSync(process.execPath, [join(__dirname, program)], {encoding: 'utf8', maxBuffer: 4 << 20});
  return output.trimEnd().split('\n').map(line => JSON.parse(line));
}
const manifest = JSON.parse(data('manifest.json'));
for (const [file, expected] of Object.entries(manifest.files)) {
  const contents = data(file);
  const actual = createHash('sha1').update('blob ' + contents.length + '\0').update(contents).digest('hex');
  assert.equal(actual, expected, file);
}
const extensions = rerun('generate.cjs');
const orientations = rerun('arcs.cjs');
assert.deepEqual(extensions, JSON.parse(gunzipSync(data('extensions.json.gz'))));
assert.deepEqual(orientations, JSON.parse(gunzipSync(data('orientations.json.gz'))));
assert.deepEqual(extensions.map(r => r.i), Array.from({length:286}, (_,i) => i));
assert.deepEqual(orientations.map(r => r.id), Array.from({length:280}, (_,i) => i));
const maps = extensions.flatMap(row => row.extensions);
const histogram = {};
for (const {value} of orientations) histogram[value] = (histogram[value] ?? 0) + 1;
assert.equal(extensions.reduce((s,x) => s+x.nodes, 0), manifest.nodes);
assert.equal(extensions.filter(x => x.extensions.length > 0).length, manifest.positive_parents);
assert.equal(maps.length, manifest.labelled_links);
assert.equal(new Set(maps.map(r => r.representative)).size, 280);
assert.deepEqual(histogram, manifest.arc_optima);
console.log(JSON.stringify({parents:extensions.length, nodes:manifest.nodes,
  labelled_extensions:maps.length, isomorphism_classes:280, arc_optima:histogram}));
