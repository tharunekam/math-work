'use strict';
const {modelThreeMasks,concurrentMasks}=require('./six-higher-model-three-number-field.js');
const {fiveAPHost}=require('./five-circular-eight-arithmetic-hosts.js');
const {equilateralFive}=require('./five-circular-eight-equilateral.js');
const {modelZeroPencil}=require('./high-model-zero/pencil.js');
function fiveEightField(id,row){const kernel=id===1?equilateralFive(modelZeroPencil):fiveAPHost(id,modelZeroPencil),masks=modelThreeMasks(kernel,row,id===1?'real':'trace');return {masks,concurrent:concurrentMasks(masks,12)};}
module.exports={fiveEightField};
if(require.main===module){const id=Number(process.argv[2]),index=Number(process.argv[3]),dir=id===1?'five-circular-eight-equilateral':'five-circular-eight-ap-'+id;console.log(JSON.stringify(fiveEightField(id,require('./'+dir+'/concurrent-steps.json').supports[index])));}
