/* Seven quartic overestimates with nine or more rectangular bank sites factor properly. */
'use strict';
const {prodZ,primitiveZ}=require('../six-higher-model-nine-projection.js');
const {grade}=require('./five-height-overlaps.js');
const factors=[
 [[0,1],[-12,1],[1024,-44,1]],[[400,-68,1],[144,-36,1]],[[720,-36,1],[-48,-4,1]],
 [[-1008,-36,1],[-240,-4,1]],[[-4,3],[-64,144,-12,3]],[[-16,3],[-4,3],[64,4,1]],[[64,-28,1],[64,36,9]]
];
function check(){
 const flat=grade(0),staggered=grade(1);
 const survivors=flat.survive.filter(z=>z.bankUpper>=9),known=factors.map(row=>primitiveZ(row.reduce((s,p)=>prodZ(s,p.map(BigInt)),[1n])).join());
 if(known.length!==survivors.length||survivors.some(z=>!known.includes(z.polynomial.join()))||staggered.survive.length)throw Error('uncertified degree-four support');
 return {rect:flat,staggered,survivingCount:survivors.length,products:factors};
}
module.exports={factors,check};
if(require.main===module)console.log(JSON.stringify(check(),null,2));
