"use strict";
const fs=require('node:fs'),assert=require('node:assert/strict');
const n=54,L=Number(process.argv[2]),action=process.argv[3],g=require('./primitive-gram').gram(n);
function write(k,v){fs.writeFileSync(k,JSON.stringify(v));}
if(action==='plain'){write('primitive-price-'+L+'.json',require('./primitive-assignment').table(n,L,g));return;}
const w=JSON.parse(fs.readFileSync('local-'+L+'.json','utf8'));
assert(w.n===n&&w.L===L);
const rec=require('./inputs-58-60.json').records[0],h=require('./lattice-small-high').lowerPanel(n,...w.spec,rec,{onlyIngredients:true}).f;
if(action==='dense'){write('primitive-local65-price-'+L+'.json',require('./primitive-assignment65').table(n,L,g,h));return;}
if(action==='local'){write('primitive-local-price-'+L+'.json',require('./primitive-assignment').table(n,L,g,h));return;}
const v=JSON.parse(fs.readFileSync('primitive-local-'+L+'.json','utf8'));assert(v.n===n&&v.L===L&&v.spec.join()===w.spec.join());
assert(action==='joint');const P=require('./primitive-conditional'),U=require('./primitive-assignment');
write('primitive-price-'+L+'.json',U.table(n,L,g));
write('primitive-condition-'+L+'.json',{local:v,joint:[1,2,4,8,16,32,64,128].map(r=>P.table(n,L,g,h,r))});
