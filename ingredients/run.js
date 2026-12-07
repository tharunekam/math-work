const a=require('node:assert/strict'),s=require('./sector/run').original();a.deepEqual(s.ingredients(74,require('./spec.json')),require('./parts.json'));console.log('original prepared ingredients');
