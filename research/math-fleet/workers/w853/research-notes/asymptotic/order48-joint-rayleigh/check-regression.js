'use strict';
const assert=require('node:assert/strict'),R=require('./spectral-regression'),P=require('./trial-price'),small=require('./direct-small');
const s=R.natural(48),x={odd:P.adjoint(s,'odd'),even:P.adjoint(s,'even')};assert.deepEqual(x,require('./adjoints.json'));
const exact=small.run(s,P,R.engine(),x);assert.deepEqual(exact,require('./exact-small-control.json'));
const test=R.check(s,P);assert.equal(test.tests,178);assert.ok(test.minMargin>0);console.log(JSON.stringify({exact,numerical:test}));
