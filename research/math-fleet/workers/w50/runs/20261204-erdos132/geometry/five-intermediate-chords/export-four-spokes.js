'use strict';
const {fourSeedPencil}=require('./four-seed-pencil.js'),model=require('./cover-4.json').terminal[1],merge=process.argv[3]===undefined?null:process.argv.slice(3,5).map(Number),B=fourSeedPencil(model,Number(process.argv[2]),false,merge);
const fs=require('node:fs');
function emit(record){const bytes=Buffer.from(JSON.stringify(record)+'\n');let start=0;while(start<bytes.length)start+=fs.writeSync(1,bytes,start,bytes.length-start);}
const encode=p=>B.K.rect(p).map(r=>r.map(String));
for(let i=0;i<B.records.length;i++){
 const z=B.build(i);
 if(B.forced){if(z.norm.size)z.groups.unshift([z.norm]);z.norm=B.forced;}
 if(z.guards.some(p=>!p.size)){emit({i,excluded:true});continue;}
 emit({i,norm:encode(z.norm),guards:z.guards.map(encode),groups:z.groups.filter(g=>g.every(p=>p.size)).map(g=>g.map(encode))});
}


