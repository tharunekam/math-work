import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import {field} from '../../projective-grids/nine-unrestricted-fibers.mjs';
import {congruenceLines} from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {runPoolSearch} from './verify-mixed-pools.mjs';
const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8'));
const extra=await read('../../pell-secant-orbits/source-models.json');
const million=await read('../prescribed-height-factors/frequent-complete.json'),first=await read('./five-source-search.json');
const starts=[...million,...first.positive].filter(r=>r.marks.length===4).map(r=>({abc:r.abc.map(String),marks:r.marks.map(m=>m[0])}));
assert.equal(starts.length,33);assert.equal(new Set(starts.map(v=>v.abc.join(','))).size,33);
const ledger=await read('./four-source-search.json'),current=await read('./four-source-fibers.json');
const previous=await read('./alternative-fibers.json'),wideFirst=await read('./wide-fiber.json'),wideSecond=await read('./second-wide-fiber.json');
const controls=[...starts,...(await read('../all-five-twist-pools/twist-inputs.json')).shapes];
const mode=process.argv[2]||'search';
if(mode==='search'){
 const mods=name=>({'complete-three-fibers.mjs':three,'nine-unrestricted-fibers.mjs':{field},'balanced-pell-orbits.mjs':{congruenceLines}}[name]);
 assert.deepEqual(runPoolSearch(starts,[...new Set(extra.flatMap(r=>r.marks))],mods),ledger);
}else if(mode==='fibers'){for(const f of current)assert.deepEqual(genericCover(f.abc),f);}
else throw Error('Use search or fibers');
const counts={};for(const t of ledger.positive){const key=t.abc.join(','),test=v=>v.abc.join(',')===key;let marks,group;
 const s=controls.find(test),old=previous.find(test),fresh=current.find(test),wide=[wideFirst,wideSecond].find(test);
 if(s){marks=s.marks;group='source';}
 else if(old||fresh){marks=(old||fresh).marks.map(v=>v[0]);group=old?'prior':'new';}
 else{assert.ok(wide);marks=[...new Set(wide.runs.flatMap(f=>f.solutions))].map(BigInt).sort((a,b)=>a<b?-1:1).map(String);group=wide===wideFirst?'widePrior':'wideNew';}
 counts[group]=(counts[group]||0)+1;assert.deepEqual(marks,t.marks.map(row=>row[0]));
 for(const [x,y]of t.marks)assert.equal(t.abc.reduce((n,a)=>n*(1n+BigInt(a)*BigInt(x)),1n),BigInt(y)**2n);
}assert.deepEqual(counts,{source:36,new:45,prior:6,wideNew:1,widePrior:1});
console.log(JSON.stringify({primitive:ledger.primitive,allHeight:ledger.positive.length,distribution:ledger.counts}));
