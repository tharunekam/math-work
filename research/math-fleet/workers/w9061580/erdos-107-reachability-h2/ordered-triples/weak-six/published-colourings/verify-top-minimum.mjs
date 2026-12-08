import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {analyzeClasses} from './top-minimum.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const n=Number(process.argv[2]),source=read('census.json').find(r=>r.result.n===n);if(!source)throw Error('Pass source size 31 or 33');
const response=await fetch(source.url);if(!response.ok)throw Error('Published input HTTP '+response.status);
const s=(await response.text()).replace(/\s/g,'');assert.match(s,/^[01]+$/);assert.equal(s.length,n*(n-1)*(n-2)/6);
const r=analyzeClasses(n,s,read('masks-'+n+'-to-16.json'));assert.deepEqual(r,read('top-minimum-'+n+'.json'));console.log(JSON.stringify({n,subsets:r.subsetCount,classes:r.classes,minimum:r.min,zeroExamples:r.zeroExamples.length}));
