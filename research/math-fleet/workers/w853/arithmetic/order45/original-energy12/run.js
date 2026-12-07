'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process');
const json=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),'utf8')),base=require('./kernel/original/input'),original=require('./kernel/original/order45'),core=require('./engine'),expected=json('result.json'),L=expected.L;
const full=process.argv.includes('--full-inputs'),raw=base.raw(),b=original.open(raw),d=json('inputs/d.json'),low=json('inputs/low.json');
const bundle={d,low,p:Object.fromEntries(['row','lag','gram'].map(k=>[k,json('inputs/'+k+'.json')]))};
if(full){const p=b.prerequisites();core.compare(p,require('./high/prerequisites.json'),'natural and physical');core.compare(b.inputs(),bundle,'all source and price inputs');}
const r=core.reconstruct(L,{raw,b,bundle},require('./kernel/graph'),require('./kernel/grid500'),original,null,null,json('settings.json').limit);
for(const k of ['scalar','graph','terminal'])core.compare(r[k],json(k+'.json'),k);
const p=core.certify(L,r,L===12?json('kernel/endpoint/receipt.json'):null,require('./kernel/original/prefix-area-counts').counts(44,L)[L]);core.compare(p,expected,'population and final claim');
if(full&&L===12)cp.execFileSync(process.execPath,[path.join(__dirname,'kernel/endpoint/verify.cjs')],{stdio:'inherit'});
console.log(JSON.stringify(p));
