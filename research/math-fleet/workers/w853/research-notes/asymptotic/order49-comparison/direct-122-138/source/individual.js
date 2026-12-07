"use strict";
function evaluate(read,L,method){
  if(!Number.isSafeInteger(L)||L<=0||(L%2)!==0)throw Error('expected a positive even displacement');
  const m={exports:{}};new Function('module',read('kernel/shell49.js'))(m);
  const fromKernel=k=>read('kernel/inputs/'+k),model=m.exports.open(fromKernel),one=model.shell(L);
  if(method==='coarse'){const rs=one.T.coarse(L);if(rs.length!==1||rs[0][0]!==49||rs[0][1]!==L||!(rs[0][2]>0))throw Error('invalid coarse comparison');return {n:49,L,method,covered:true,comparison:rs[0]};}
  if(method==='priced'){const v=one.T.priced(L,true,true,model.p.gram);return {n:49,L,method,covered:!v.failures.length,comparison:v};}
  if(method==='direct'){const v=one.M.direct(L,0,true);return {n:49,L,method,covered:v.missing.length===0,comparison:v};}
  throw Error('supported methods are coarse, priced and direct');
}
module.exports={evaluate};