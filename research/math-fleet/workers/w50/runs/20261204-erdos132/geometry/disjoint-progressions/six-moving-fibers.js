'use strict';
const {charts}=require('./six-generic-lines.js');
const {grade:localWords}=require('./six-moving-words.js');
const {grade:fiber}=require('./six-physical-residue.js');
const {divZ}=require('../six-higher-model-nine-projection.js');
function make(id,f){
 const [Z,R]=charts[id],half=v=>v.map(a=>a+'/2'),quarter=v=>v.map(a=>a+'/4');
 return {id,p:f,q:[['1','0'],['1','0'],half(Z),half(Z),quarter(R)]};
}
function run(id,heights,precomputed=null){
 const w=precomputed||localWords(id),out=[];
 for(const f of heights){
  const p=f.map(BigInt),words=w.generic.slice();for(const v of w.exceptional)if(v.p.length>=f.length&&divZ(v.p.map(BigInt),p))words.push(...v.words);
  out.push(fiber(make(id,f),0,words));
 }return out;
}
module.exports={make,run};if(require.main===module)for(const [id,heights] of require('./six-moving-heights.json').entries())console.log(JSON.stringify(run(id,heights)));
