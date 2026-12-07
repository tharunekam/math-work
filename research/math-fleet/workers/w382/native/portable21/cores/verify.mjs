import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {decodePopulation} from './decode.mjs';
import {commonRightCore} from './cores.mjs';
import {rightOracle} from '../../portable22/cores/right-oracle.mjs';
const file=p=>readFileSync(new URL(p,import.meta.url));
const corpus='../../../census/population21/',m=JSON.parse(file(corpus+'manifest.json')),r=JSON.parse(file('minimal.json'));
const chunks=m.chunks.map(c=>{const b=file(corpus+c.name);assert.equal(createHash('sha256').update(b).digest('hex'),c.sha256);return b;});
const {low,high}=decodePopulation(m,chunks),oracle=rightOracle();
for(const expected of r.rows){
  const i=expected.index,w=low[i]+high[i]*2**32;
  assert.deepEqual({...commonRightCore(low,high,w,oracle,20),index:i},expected);
}
const masks=r.rows.map(c=>[Number(c.core)>>>0,Math.floor(Number(c.core)/2**32)]);
let union=0;for(let i=0;i<low.length;i++)if(masks.some(([l,h])=>((low[i]&l)>>>0)===l&&(high[i]&h)===h))union++;
assert.equal(union,r.union);console.log(JSON.stringify({corpus:m.masks,covered:union,cores:masks.length}));
