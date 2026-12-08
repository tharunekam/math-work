'use strict';
const {partition}=require('./canonical-observers.js');
const {modelThreeMasks,concurrentMasks}=require('../six-higher-model-three-number-field.js');
function fieldBatch(model,supports,start,count){
 const K=partition(model),min=model===0?8:4,results=[];
 for(let i=start;i<Math.min(supports.length,start+count);i++){
  const masks=modelThreeMasks(K,supports[i]),groups=concurrentMasks(masks,min);
  const survivor=groups.pieces.filter(x=>x.wild.length>=min||x.atoms.length>0);
  results.push({i,candidates:supports[i].recordIds.length,fieldFactors:groups.pieces.length,nonempty:masks.pieces.reduce((v,z)=>v+z.masks.length,0),scale:groups.scale,survivor});
 }return results;
}
if(require.main===module){const [m,i,n]=process.argv.slice(2).map(Number),input=require('./model-'+(m===0?'zero':'five')+'-traces.json');console.log(JSON.stringify(fieldBatch(m,input.rows,i,n)));}
module.exports={fieldBatch};