'use strict';
const {absoluteQuartets,diameterOrbits}=require('./verify_lower_endpoints.js');
const {grade}=require('./verify_convex_angles.js');
function endpointSectors(limit,indices){
  const graphs=diameterOrbits(7).records;
  if(graphs.length!==1)throw Error('unexpected number of C7 orbits');
  const bits=absoluteQuartets([3])[0].bits;
  const [first]=grade(7,graphs,bits,2,true,{firstLayer:true});
  const rows=[];
  for(const index of indices){
    const seed=first.sectors[index];if(!seed)throw Error('nonexistent sector');
    const unique=new Map();
    const [result]=grade(7,[{...graphs[0],seed}],bits,limit,true,{capture:word=>unique.set(word.join(''),word)});
    rows.push({sector:index,seed,result,fully_ranked:[...unique.values()]});
  }
  return {order:7,sectors:first.sectors.length,limit,rows};
}
module.exports={endpointSectors};
if(require.main===module){
 const limit=Number(process.argv[2])||250;
 const ids=process.argv.slice(3).map(Number);
 console.log(JSON.stringify(endpointSectors(limit,ids)));
}
