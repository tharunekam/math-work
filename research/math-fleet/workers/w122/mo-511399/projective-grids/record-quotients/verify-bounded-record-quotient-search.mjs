import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
import {records,search,thirdImage} from './verify-record-isogeny-descent.mjs';
import {fourSources,runFour} from './verify-two-by-four-quotient-descent.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const expected=read('./bounded-record-quotient-search.json');
const dir=process.argv[2];
const src=await records(dir),proof=read('./record-isogeny-descent.json');
for(let i=0;i<113;i++){
 const c=src[i],direct=thirdImage(c),preimage=proof.third[i];
 const row={index:i,source:search(c,6,'source'),quotient:search(direct,5,'three')};
 if(preimage.index>1)row.enlarged=search(preimage,6,'three');
 deepStrictEqual(row,expected.six[i]);
}
const groups=runFour(await fourSources(dir));
deepStrictEqual(groups,read('./two-by-four-quotient-descent.json'));
for(let i=0;i<groups.length;i++){
 const c=groups[i],{largest,minimumNext,...result}=search(c,c.gs.length<=8?6:5,'two');
 deepStrictEqual({index:i,...result},expected.four[i]);
}
console.log('Verified the bounded search on 113 order-six sources and on all 110 order-four quotient subgroups.');
