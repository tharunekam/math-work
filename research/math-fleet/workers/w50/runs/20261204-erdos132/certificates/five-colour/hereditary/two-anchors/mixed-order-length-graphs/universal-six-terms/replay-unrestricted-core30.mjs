import fs from 'node:fs';
import {chartPaths,ambientPaths,maximalCharts,subcores,ambientExact,comparePrimary} from './unrestricted-core30.mjs';
const read=k=>JSON.parse(fs.readFileSync(new URL(k,import.meta.url)));
const paths=chartPaths(30),ambient=ambientPaths(30,paths),outside=ambientExact(ambient),maximal=maximalCharts(paths),subordinate=subcores(maximal),cross=comparePrimary(subordinate,read('./core30-primary-samples.json').samples);
for(const [name,answer] of [['core30-paths.json',ambient],['core30-offgrid-exact.json',outside],['core30-maximal.json',maximal],['core30-subcores.json',subordinate],['core30-primary-crosswalk.json',cross]])if(JSON.stringify(read('./'+name))!==JSON.stringify(answer))throw Error(name+' mismatch');
console.log(JSON.stringify({prefixes:paths.length,angularTests:ambient.table.reduce((s,r)=>s+r.tested,0),positiveCores:subordinate.samples.map(s=>[s.v,s.e,s.occurrences]),primaryComparisons:cross.length}));
