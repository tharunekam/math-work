'use strict';
function finiteHostBank(model,cutoff,field,bank,ip,boxes,graph,grade,subsets) {
 if(model.d||model.H.length!==cutoff)throw Error('not a rigid host at the indicated chord level');
 const K=field(model.h,model.P.map(q=>q[0]));if(K.old.length!==cutoff)throw Error('chord mismatch');
 const B=bank(model.h,0,K,ip,boxes),points=B.sites.filter((s,i)=>i<5||s.fresh<=8-cutoff).map(s=>s.iv),result=grade(B,points,5,graph);
 const out={order:model.h,indices:model.P.map(q=>q[0]),eligibleAxes:B.axes.filter(a=>a.bs.length<=8-cutoff).length,calibrated:points.length,...result};
 if(cutoff===5){const v=subsets(graph(B,points,5));out.maxByPaletteSize=v.maxBySize;out.paletteCount=v.palettes;}
 return out;
}
module.exports={finiteHostBank};
