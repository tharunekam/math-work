'use strict';
const {modp,pg}=require('./six-higher-eight-pin-curve-sieve.js'),{gcdV}=require('./six-higher-model-one-reflected-spokes.js'),{divRows}=require('./six-higher-model-three-step-projection.js');
function squarefreeSecondAngle(M){if(M.length<2)return M;const D=M.slice(1).map((q,i)=>q.map(t=>t*BigInt(i+1))),at=(P,x)=>{const v=P.map(q=>q.reduceRight((z,t)=>modp(z*x+Number(t%65521n)),0));while(v.length&&!v.at(-1))v.pop();return v;};
 for(const x of [37,43,61]){const p=at(M,x),d=at(D,x);if((p.length===M.length||d.length===D.length)&&pg(p,d).length===1)return M;}
 const g=gcdV(M,D);if(g.length<=1)return M;const m=divRows(M,g);if(!m)throw Error('inexact squarefree second-angle division');return m;
}
module.exports={squarefreeSecondAngle};
