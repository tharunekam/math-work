'use strict';
const {grades}=require('./primary-four-midpoints-punctured-five.cjs');
const run=()=>[{name:'gapped-progression',core:[0,1,2,4],single:null,field:[]},{name:'hexagon-plus-antipodes',hexagon:true,single:null}].map(grades);
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
module.exports={run};
