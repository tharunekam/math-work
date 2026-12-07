'use strict';
function specialize(raw,bundle,base){
 const a=base.open(raw),A=a.A,old=JSON.parse(A.low['source-and-inputs.json']);
 const before='.filter(x=>x*n*n<=100000*L)',after='.filter(x=>(x===600?500:x)*n*n<=100000*L)';
 const edit=s=>{if(s.split(before).length!==2)throw Error('variance selector');return s.replace(before,after);};
 old.sources['threshold-grid.js']=edit(old.sources['threshold-grid.js']);
 const p='kernel/inputs/prior/',data={...raw,[p+'original-low/source-and-inputs.json']:JSON.stringify(old),[p+'solver.js']:edit(raw[p+'solver.js'])};
 const b=base.open(data),k=b.eng.assemble(45,b.A,bundle.d),r=k.runtime({sources:k.std,data:k.data});
 const low={rows:[r.get('raw-variance-assignment').pricesForVariance(45,500,1700)],jointRows:[r.get('joint-capacity-second').pricesForVariance(45,500,1700)]};
 if(low.rows[0].qlo!==500||low.jointRows[0].qlo!==500||low.rows[0].maxVariance!==727401)throw Error('variance bound');
 return {raw:data,b,bundle:{...bundle,low}};
}
module.exports={specialize};
