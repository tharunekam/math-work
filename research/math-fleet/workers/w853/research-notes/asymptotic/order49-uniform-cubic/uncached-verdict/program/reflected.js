'use strict';
function source(s){
 function once(a,b){if(s.split(a).length!==2)throw Error('reflection mark anchor '+a);s=s.replace(a,b);}
 once('traceNorm,negativeOp){','traceNorm,negativeOp,evenOp,antiLow){');
 once('function vector(mark,allRest){','const evenTrace=convert(min(traceNorm,max(0,add(sub(1,div(antiLow,2)),mul(2,tau))))),evenHigh=convert(min(evenOp,eta));\n  const evenSq=rem<mup(evenTrace,evenHigh)?rem:mup(evenTrace,evenHigh);\n  function vector(mark,allRest){');
 once('const markedTrace=allRest?h1-low:tn,markedSq=allRest?rem:sq,markedOp=allRest?sep:ep;','const markedTrace=allRest===2?evenTrace:allRest?h1-low:tn,markedSq=allRest===2?evenSq:allRest?rem:sq,markedOp=allRest===2?evenHigh:allRest?sep:ep;');
 once('let total=0n;','const evenMarked=marks.slice(1).map(m=>vector(m,2));let total=0n;');
 once('if(k%2===0){const nv=','if(k%2===1){const z=ceil(evenMarked[t-1][k]*W,marks[t]);if(z<bound)bound=z;}\n      if(k%2===0){const nv=');
 return s;
}
function medium(s){const x='const stricter=computeTail(N,r,eta,xiSound,power(finiteF,2),eig.low,traceC,add(signedOp,varV))';if(s.split(x).length!==2)throw Error('tail caller');
return s.replace(x,'const baseAnti=sub(q(131444,100000),mul(q(12557,1000000),sqrtup(q(L))));const antiLow=max(0,mul(power(vmin,2),baseAnti),sub(baseAnti,mul(q(534,1000),sqrtup(deltaSq)))); const stricter=computeTail(N,r,eta,xiSound,power(finiteF,2),eig.low,traceC,add(signedOp,varV),evenCap,antiLow)');}
function bind(c){const e=c.eng;return {...c,eng:{...e,assemble(n,a,d){const k=e.assemble(n,a,d);function patch(v){return {...v,'signed-finite-angular.js':source(v['signed-finite-angular.js']),'medium-primitive-54.js':medium(v['medium-primitive-54.js'])};}return {...k,std:patch(k.std),advanced:patch(k.advanced)};}}};}
module.exports={bind,source,medium};
function extend(old){const v=old.source;old.source=function(text){let s=v(text);function replace(a,b){if(s.split(a).length!==2)throw Error('pure hook '+a);s=s.replace(a,b);}
replace('negativeOp,evenOp,antiLow){','negativeOp,evenOp,antiLow,rowSquare){');
const defs="function comb(n,j){if(j<0||j>n)return 0n;let c=1n;for(let a=1;a<=j;a++)c=c*BigInt(n+1-a)/BigInt(a);return c;}\nfunction pure(k){if(k%2||!convert(leading))return 0n;const j=k/2,m=Math.floor(N/2),c=min(q(1,2),max(q(1,2*m),div(rowSquare,mul(N,power(leading,2))))),a=Number(c[1]/(2n*c[0]));if(a<0||a>m)throw Error('cap');const u=sub(q(1,2),mul(a,c)),v=add(mul(comb(a,j),power(c,j)),mul(comb(a,j-1),power(c,j-1),u));return convert(div(mul(power(q(N),k),power(leading,k),power(v,2)),comb(N,k)),false);}\n";
replace('let total=0n;',defs+'let total=0n;');replace('    total+=ceil(BigInt(data.squaredMillionths[k])*bound,1000000n);',"    const C=BigInt(data.squaredMillionths[k]),P=globalThis.keepEven49?pure(k):0n,apply=v=>ceil(C*v,1000000n);let cost=apply(bound);if(P>0n){let adverse=apply(unmarked[k])-P;for(let j=1;j<marks.length;j++)for(const H of [restMarked[j-1][k],negativeMarked[j-1][k]]){const residual=apply(H)-P;if(residual<0n)throw Error('oversized core');const upper=ceil(residual*W,marks[j]);if(upper<adverse)adverse=upper;}const net=adverse-P;if(net<cost)cost=net;}total+=cost;");
replace('return up(q(total,W));','return up(q(total>0n?total:0n,W));');return s;};const medium=old.medium;old.medium=function(text){const s=medium(text),a='),evenCap,antiLow)';if(s.split(a).length!==2)throw Error('pure medium');return s.replace(a,'),evenCap,antiLow,rowSquare)');};return old;}
module.exports=extend(module.exports);