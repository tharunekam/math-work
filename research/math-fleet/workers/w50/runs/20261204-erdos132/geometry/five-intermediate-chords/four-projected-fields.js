'use strict';
const fs=require('node:fs'),{fourSeedPencil}=require('./four-seed-pencil.js'),{modelThreeMasks,concurrentMasks}=require('../six-higher-model-three-number-field.js');
function gradeFourPhase(B,s){
 const K={...B.K,D:[]},kernel={K,records:B.records.map((_,i)=>({word:i})),build:i=>{const z=B.build(i);return {r:z.norm,off:K.one,central:K.one,forbidden:z.guards,options:z.groups};}};
 const full=modelThreeMasks(kernel,{poly:s.phasePolynomial,recordIds:s.ids},'phase'),q=concurrentMasks(full,10);
 return {phasePolynomial:s.phasePolynomial,recordCount:s.ids.length,scale:q.scale,fields:q.pieces.length,eligible:q.pieces.filter(p=>p.wild.length>=10||p.atoms.length)};
}
module.exports={gradeFourPhase};
if(require.main===module){const data=JSON.parse(fs.readFileSync(process.argv[2])),B=fourSeedPencil(require('./cover-4.json').terminal[1],data.chart);
 const i=Number(process.argv[3]||0),end=process.argv[4]?Number(process.argv[4]):data.supports.length;
 console.log(JSON.stringify({chart:data.chart,first:i,end,results:data.supports.slice(i,end).map(v=>gradeFourPhase(B,v))}));}
