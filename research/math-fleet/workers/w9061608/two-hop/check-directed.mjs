import assert from "node:assert/strict";
let tests = 0;
for (let matrix = 0; matrix < 2 ** 9; ++matrix) {
  const rows = Array.from({length: 3}, (_, i) => (matrix >> (3 * i)) & 7);
  for (let v = 0; v < 3; ++v) {
    for (let used = 0; used < 16; ++used) {
      for (let active = 0; active < 16; ++active) {
        let cut = 0;
        let original = active;
        for (let j = 0; j < 3; ++j) {
          const vertex = 1 << j;
          if (!(rows[v] & vertex) || (used & vertex)) continue;
          original = (original ^ (original & rows[j])) | (original & (used | vertex));
          cut |= rows[j] ^ (rows[j] & vertex);
        }
        const paired = (active ^ (active & cut)) | (active & used);
        assert.equal(paired, original);
        ++tests;
      }
    }
  }
}
console.log(JSON.stringify({graphs:512, tests, matched:true}));
