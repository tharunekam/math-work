import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {testFamilies} from '../uniform-thirteen/check.mjs';
const raw=gunzipSync(readFileSync(new URL('markstrom-335.gz',import.meta.url)));
if(raw.length!==958*70)throw Error('source archive length');
const words=[];
for(let p=0;p<raw.length;p+=70){
  let word='';for(let i=0;i<560;i++)word+=(raw[p+(i>>3)]>>(i&7))&1;
  words.push(word);
}
const result=testFamilies(words,16,759);
if(result.counts[335]!==958||result.hits.length||result.nodes!==4670)throw Error('unexpected upper test');
console.log(JSON.stringify(result));
