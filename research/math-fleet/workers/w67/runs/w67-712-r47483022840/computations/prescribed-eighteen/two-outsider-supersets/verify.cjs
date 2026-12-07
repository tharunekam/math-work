'use strict';
const fs=require('node:fs'),path=require('node:path'),{gunzipSync}=require('node:zlib');
const raw=gunzipSync(fs.readFileSync(path.join(__dirname,'E335.bin.gz')));
if(raw.length!==958*70)throw Error('unexpected catalogue');
const tab=Array.from({length:256},(_,v)=>Array.from({length:8},(_,b)=>v>>b&1).join(''));
const words=Array.from({length:958},(_,i)=>Array.from(raw.subarray(i*70,i*70+70),b=>tab[b]).join(''));
const {heredBatch,allLayouts,colorLayout}=require('./search.cjs');
const data=heredBatch(words,0,958),layouts=allLayouts(words,data.flags,0,data.flags.length);
const T=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)T.push(1<<i|1<<j|1<<k);
let last=-1,K,hist={};for(const r of layouts){if(r[4]!==481)throw Error('score');if(r[0]!==last){last=r[0];K=T.filter((_,i)=>words[last][i]==='1');}const x=colorLayout(K,r);hist[x.stage]=(hist[x.stage]||0)+1;if(x.sat)throw Error('481 found');}
if(data.tested!==114960||data.pass!==9817||data.nodes!==3061000||layouts.length!==15159||hist.uv!==12505||hist.parity!==2654)throw Error('totals');
const control=JSON.parse(fs.readFileSync(path.join(__dirname,'control-480.json')));
const hit=colorLayout(control.K,control.l,480);if(!hit.sat||hit.witness.size!==480||hit.nodes!==8)throw Error('positive control');
console.log(JSON.stringify({types:958,outsiderFlags:data.tested,firstPassNodes:data.nodes,survivingFlags:data.pass,spokeLayouts:layouts.length,parityContradictions:hist.parity,uvContradictions:hist.uv,positiveEdges:480,positiveNodes:hit.nodes}));
