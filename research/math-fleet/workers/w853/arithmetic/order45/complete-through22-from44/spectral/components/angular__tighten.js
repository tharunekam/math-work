'use strict';
function tighten(source){
 const init='const h1=convert(traceNorm),hi=convert(eta)',branch='moment[j]=a+mup(rem,b)+mup(mup(m-W,markedSq),e);b=mup(b,sep);',powers='let a=W,b=W,e=W,m=W;';
 if(source.split(init).length!==2||source.split(branch).length!==2||source.split(powers).length!==2)throw Error('unexpected tail implementation');
 return source.replace(init,'const fixedSquare=convert(F2),linkedRest=convert(max(0,sub(F2,power(eta,2))));'+init).replace(powers,'let wholePower=W;'+powers).replace(branch,'const c1=a+mup(linkedRest,b),c2=mup(fixedSquare,wholePower),base=c1<c2?c1:c2;moment[j]=base+mup(mup(m-W,markedSq),e);wholePower=mup(wholePower,hi);b=mup(b,sep);');
}
function bind(core){const e=core.eng;return {...core,eng:{...e,assemble(n,A,d){const k=e.assemble(n,A,d),name='signed-finite-angular.js';const boot=s=>({...s,[name]:tighten(s[name])});return {...k,std:boot(k.std),advanced:boot(k.advanced)};}}};}
module.exports={tighten,bind};