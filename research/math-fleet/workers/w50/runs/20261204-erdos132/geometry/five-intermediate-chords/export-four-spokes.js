'use strict';
const {fourSeedPencil}=require('./four-seed-pencil.js'),model=require('./cover-4.json').terminal[1],B=fourSeedPencil(model,Number(process.argv[2]));
const encode=p=>B.K.rect(p).map(r=>r.map(String));
for(let i=0;i<B.records.length;i++){
 const z=B.build(i);
 if(z.guards.some(p=>!p.size)){console.log(JSON.stringify({i,excluded:true}));continue;}
 console.log(JSON.stringify({i,norm:encode(z.norm),guards:z.guards.map(encode),groups:z.groups.filter(g=>g.every(p=>p.size)).map(g=>g.map(encode))}));
}
