"use strict";
function make(n,L,A,d,p,E,fac,localTools,physical){
 const h=physical.atEnergy(L),g=d.data['inputs-58-60.json'],tag=n+'-'+n,dx={data:{...d.data,['variance-'+tag+'-600.json']:A.lowGrid},sources:{...d.sources}};
 const sm='small-58-60.js',mk='medium-'+tag+'.js',a=g.shape.minimumRawOverlap,b=g.mediumShape.maximumRawEntry;
 if(!dx.sources[sm].includes(a)||!dx.sources[mk].includes(b))throw Error('shape specialization literals');
 dx.sources[sm]=dx.sources[sm].replaceAll(a,h.minimumRawOverlap);
 dx.sources[mk]=dx.sources[mk].replaceAll(b,h.maximumRawEntry);
 const AA={...A,physical:k=>{if(k!==L)throw Error('wrong energy cap');return h;}};
 const M=fac.factory(n,AA,dx,p,E),T=localTools.localTools(n,AA,dx,E);return {M,T,h};
}
module.exports={make};