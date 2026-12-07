import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {left22} from '../left/enumerate.mjs';
import {rightOracle} from './right-oracle.mjs';
import {commonCore} from './common-core.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const expected=read('minimal.json'),caps=read('../../../checker/forward-capacities-45.json').capacities,words=[];
for(let i=0;i<1024;i++)for(const x of left22(caps,i).words)words.push(x);
words.sort((a,b)=>a-b);
const oracle=rightOracle();
for(const r of expected.cores)assert.deepEqual(commonCore(words,Number(r.origin),oracle),r);
const hist=new Array(expected.cores.length+1).fill(0);
for(const value of words){const w=BigInt(value);hist[expected.cores.filter(c=>(BigInt(c.core)&w)===BigInt(c.core)).length]++;}
assert.deepEqual(hist,expected.coverage.membership_histogram);
console.log(JSON.stringify({cores:expected.cores.length,physical_words:words.length,covered:words.length-hist[0]}));
