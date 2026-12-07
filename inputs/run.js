const a=require('node:assert/strict'),sc=require('./sector/run').original();a.deepEqual(sc.ingredients(56,require('./spec.json')),require('./parts.json'));console.log('physical inputs energy 56');
