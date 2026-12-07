"use strict";
function adapt(sources){
 const out={...sources},key="medium-primitive-54.js";let s=out[key];
 const mark="ec=min(ec,fem);";if(s.split(mark).length!==2)throw Error("signed quintic anchor");
 s=s.replace(mark,`ec=min(ec,fem);
 const secondLow=max(dual,power(eig.low,2)),muSquare=power(secondLow,2);
 const p4=chosen.reduce((v,c)=>min(v,q(c.g[2],1000)),mul(power(peak,2),F2));
 const diagSq=typeof averageRowSquare==="undefined"?mul(rowSquare,F2):averageRowSquare;
 const third=typeof signedCube==="undefined"?cubeUpperBound:signedCube;
 const dVar=max(0,sub(diagSq,muSquare));
 const centeredEntrySquare=max(0,sub(p4,muSquare));
 const sixthUpper=min(mul(F2,power(eta,4)),add(power(eta,6),mul(restSquare,power(xiSound,4))));
 const f5upper=add(div(add(add(mul(evenCap,dVar),mul(2,sqrtup(mul(centeredEntrySquare,sixthUpper)))),div(mul(third,F2),3)),N),add(div(mul(8,peak,rowSquare,F2),N*N),div(mul(q(24,5),peak,p4),N*N*N)));
 ec=min(ec,f5upper);`);
 out[key]=s;return out;
}module.exports={adapt};
