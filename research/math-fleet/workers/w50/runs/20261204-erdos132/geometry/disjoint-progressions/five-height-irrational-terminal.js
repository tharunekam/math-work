'use strict';
const {make,grade}=require('./five-height-residue.js');
const heights=require('./five-height-quadratic-cubic.json');
function verify(){
 const records=[];
 for(const h of [0,1]){
  const base=make(h),siteCap=h?11:9;
  for(const f of heights[h]){
   const points=grade(base,f,2,false);
   if(points.max<siteCap){records.push({h,...points});continue;}
   const edges=grade(base,f,3,true);
   if(edges.survivors)throw Error('potential height '+f.join());
   records.push({h,...points,mutual:edges});
  }
 }
 return records;
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify()));
