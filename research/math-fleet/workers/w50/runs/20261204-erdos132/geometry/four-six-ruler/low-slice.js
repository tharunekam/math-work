'use strict';
const G=require('./generic-slice.js'),H=require('./slice-geometry.js');
function low(swap,minimum=7){const C=G.field(swap),q=G.low(C,minimum);if(q.free)throw Error('unconstrained low observer');let max=0,fields=0,degree=0;const hits=[];
 for(const z of q.large){const p=z.p.map(BigInt);degree=Math.max(degree,p.length-1);for(const a of H.fiber(C,p,z.ids,[0,1,2,3,4,5])){fields++;max=Math.max(a.unsigned,max);if(a.unsigned>=minimum)hits.push({p:z.p,ids:z.ids,unsigned:a.unsigned});}}
 return {swap,maximumNominal:q.maximum,profiles:q.large.length,fields,maxDegree:degree,maximumUnsigned:max,hits};}
module.exports={low};