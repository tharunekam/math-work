import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {encode16,admissible} from './input/formula.mjs';
import {gunzipSync} from 'node:zlib';
const files=JSON.parse(fs.readFileSync('input/pins.json')).upstream_blobs;
for(const [file,sha] of Object.entries(files)) {
  const buf=fs.readFileSync('input/'+file);
  if (createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex')!==sha) throw Error(file);
}
const original=fs.readFileSync('input/V6.lean','utf8'), replay=fs.readFileSync('input/replay.mjs','utf8');
const text=replay.slice(replay.indexOf('function makeInputs'),replay.indexOf('function replayCase'));
const {raw,inputs}=Function(text+';return makeInputs')()(original,encode16,admissible);
const winners=new Map(JSON.parse(gunzipSync(fs.readFileSync('input/winners.json.gz'))).results.map(x=>[x.i,x.choices]));
const old=JSON.parse(fs.readFileSync('all-pivots.json'));
const oldOne=new Set(old.rows.map(c=>c.caseIndex));
let corpus='';
for(const row of raw) corpus+=row.length+' '+row.join(' ')+'\n';
const cases=[];
for(let idx=0;idx<990;idx++) {
  const w=inputs(idx),hints=[...new Set([...(winners.get(idx)||[]),...w.choices].map(l=>l>>1))];
  const metric=JSON.parse(fs.readFileSync('input/full-metrics.json')).cases[idx];
  cases.push({index:idx,word:w.word,hints,units:w.units,prev:oldOne.has(idx)||w.choices.length===0,choices:w.choices.length});
  corpus += idx+' '+w.word+' '+w.units.join(' ')+' '+hints.length+' '+hints.join(' ')+'\n';
}
fs.writeFileSync('matrix-and-cases.txt',corpus);
fs.writeFileSync('formula.json',JSON.stringify({raw,cases}));
