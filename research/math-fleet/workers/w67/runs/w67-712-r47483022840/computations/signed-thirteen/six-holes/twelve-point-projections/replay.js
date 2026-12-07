const assert=require("node:assert/strict");
const r=require("./enumerate-four.js").enumerateFourHoleSystems();
assert.deepEqual(r,require("./four-hole-roster.json"));
const z=require("./projection-receipt.json");
assert.deepEqual(require("./verify-four.js").verifyFourHoleMass(r.canonical),z.orbitCheck);
assert.deepEqual(require("./project-six.js").restrictedFourHoleTypes(),z.byUnderlyingGraph);
console.log(JSON.stringify({allChecksPassed:true,types:r.canonical.length,projectionTypes:new Set(Object.values(z.byUnderlyingGraph).flatMap(Object.keys)).size}));
