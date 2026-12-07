'use strict';
const fs=require('node:fs'),path=require('node:path');
const {heredBatch,allLayouts,colorLayout}=require('../two-outsider-supersets/search.cjs');
const read=p=>fs.readFileSync(path.join(__dirname,'..',p));
const rosters=['shared-334-exchanges/E334.bin','shared-334-component-closure/E334-extra.bin','shared-334-star/E334-stars.bin','shared-334-star-neutral/E334-stars-neutral.bin','shared-334-induced/induced-270-272.bin','shared-334-induced/induced-270-272-neutral.bin'];
const raw=Buffer.concat(rosters.map(read));
if(raw.length!==34556*70)throw Error('input sizes');
const byte=Array.from({length:256},(_,v)=>Array.from({length:8},(_,b)=>v>>b&1).join(''));
const words=Array.from({length:34556},(_,i)=>Array.from(raw.subarray(i*70,i*70+70),v=>byte[v]).join(''));
const T=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)T.push(1<<i|1<<j|1<<k);
const report={tested:0,nodes:0,flagCount:0,layouts:0,uv:0,parity:0};
for(let lo=0;lo<words.length;lo+=40){const a=heredBatch(words,lo,Math.min(lo+40,words.length),334);report.tested+=a.tested;report.nodes+=a.nodes;report.flagCount+=a.pass;const layouts=allLayouts(words,a.flags,0,a.flags.length);report.layouts+=layouts.length;
 for(const row of layouts){if(row[4]!==481)throw Error('nonbinding score');const K=T.filter((_,i)=>words[row[0]][i]==='1'),res=colorLayout(K,row);if(res.sat||!['uv','parity'].includes(res.stage))throw Error('unexpected terminal');report[res.stage]++;}}
const expected=JSON.parse(read('mark14-E334-components/receipt-34556.json'));for(const j of Object.keys(report))if(expected[j]!==report[j])throw Error(j);console.log(JSON.stringify(report));
