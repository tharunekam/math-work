"use strict";
function make(n,L,A,d,p,E,fac,localTools,physical){
 const h=physical.atEnergy(L),g=d.data['inputs-58-60.json'],tag=n+'-'+n,dx={data:{...d.data,['variance-'+tag+'-600.json']:A.lowGrid},sources:{...d.sources}};
 const sm='small-58-60.js',mk='medium-'+tag+'.js',a=g.shape.minimumRawOverlap,b=g.mediumShape.maximumRawEntry;
 if(!dx.sources[sm].includes(a)||!dx.sources[mk].includes(b))throw Error('shape specialization literals');
 dx.sources[sm]=dx.sources[sm].replaceAll(a,h.minimumRawOverlap);
 dx.sources[mk]=dx.sources[mk].replaceAll(b,h.maximumRawEntry);
 const rr=physical.rows(L);
 for(const k of [sm,mk]){
 const oldLo='down(sub(1,div(mul(q(294,100),high),N)))',oldHi='up(add(add(1,div(mul(10,high),N)),mul(2,m,e,q(656,1000),power(ratio,2))))';
 if(!dx.sources[k].includes(oldLo)||!dx.sources[k].includes(oldHi))throw Error('row specialization missing');
 dx.sources[k]=dx.sources[k].replace(oldLo,'max(q('+rr.rowLo+',1000000000),'+oldLo+')').replace(oldHi,'(le(q('+rr.rowHi+',1000000000),'+oldHi+')?q('+rr.rowHi+',1000000000):'+oldHi+')');
 }
 const AA={...A,physical:k=>{if(k!==L)throw Error('wrong energy cap');return h;}};
 const M=fac.factory(n,AA,dx,p,E),T=localTools.localTools(n,AA,dx,E);return {M,T,h};
}
module.exports={make};