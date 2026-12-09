'use strict';
const {setup}=require('./primary-eight-simultaneous-order.cjs');
const {table,solve,layout}=require('./primary-eight-transversal-degrees.cjs');
const {forestCatalog,search}=require('./primary-eight-colored-forest.cjs');
const {graphOrbits}=require('./diameter-blocks.cjs');
function checkedOrders(i,records,excluded=[197,200]){
 const q=layout(8,graphOrbits(8,9,11)[i]),geom=setup(excluded),accepted=[],rejected={};
 for(let j=0;j<records.length;j++){const v=records[j],test=geom.classify(v.H,v.P,q,v.g);
  if(test.ok)accepted.push(j);else rejected[test.reason]=(rejected[test.reason]||0)+1;
 }
 return {i,excluded,total:records.length,accepted,rejected};
}
function stage(i,excluded=[197,200]){
 const db=table(excluded),result=search(i,db,forestCatalog(db),solve(i,db)),counts={};
 for(const row of result.rows)counts[row.c]=(counts[row.c]||0)+1;
 return {i,excluded,counts,rows:result.rows};
}
module.exports={checkedOrders,stage};
if(require.main===module){const i=Number(process.argv[2]),excluded=(process.argv[4]||'197,200').split(',').map(Number);
 if(process.argv[3]==='models')console.log(JSON.stringify(checkedOrders(i,require('./primary-eight-joint-'+i+'.json').records,excluded)));
 else console.log(JSON.stringify(stage(i,excluded)));}
