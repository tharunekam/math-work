"use strict";
function adapt(sources){
 const k='medium-primitive-54.js',out={...sources};let s=out[k];const a=' const c=[q(1)],p=[q(1)]';
 const floor='const signedNormFloor=power(max(0,sub(mul(power(vmin,2),sub(sqrtup(mul(varianceLow,low)),q(1,1000000000))),mul(add(2,t),sqrtup(div(mul(q(1391,1000),deltaSq),N))))),2);const earlySecond=max(dual,power(eig.low,2),add(earlyTrace[0],signedNormFloor));\n';
 s=s.replace(a,floor+a).replace('return k%2===0&&k/2<=earlyTrace.length?','if(k===2)return earlySecond;return k%2===0&&k/2<=earlyTrace.length?');
 s=s.replace('const secondLow=max(dual,power(eig.low,2))','const secondLow=earlySecond')
 .replace('const inner=l+j===2?max(tpMoment, power(eig.low,2)):power(eig.low,l+j);','const inner=l+j===2?earlySecond:power(eig.low,l+j);');
 out[k]=s;return out;
}
module.exports={adapt};