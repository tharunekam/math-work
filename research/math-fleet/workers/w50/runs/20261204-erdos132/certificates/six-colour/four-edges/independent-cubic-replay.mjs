import fs from 'node:fs';
import {decodeWord} from './wide-shapes.mjs';
function replayCertificate(mat,certificate){
 const coeff=certificate.terms.map(t=>Number(t.coefficient));const factor=(u,x)=>u.length===1?x[u[0]]:x[u[0]]-x[u[1]];
 const scale=Number(certificate.denominator)*(certificate.factors.filter(f=>f.length===2).length%2?-1:1);
 const terms=certificate.terms.map(t=>t.rows.flatMap(a=>t.columns.map(b=>[mat[0][a],mat[0][b],mat[a][b]])));
 let maxAbs=0;for(let code=0;code<4096;code++){const x=Array.from({length:6},(_,i)=>(code>>2*i)&3);let sum=0;
  for(let j=0;j<terms.length;j++){const v=terms[j].map(([a,b,c])=>x[a]+x[b]-(c<0?0:x[c]));const [a,b,c,d,e,f,g,h,i]=v;
    const term=coeff[j]*(a*(e*i-h*f)-b*(d*i-g*f)+c*(d*h-g*e));if(!Number.isSafeInteger(term))throw Error('nonexact summand');sum+=term;if(!Number.isSafeInteger(sum))throw Error('nonexact sum');maxAbs=Math.max(maxAbs,Math.abs(term),Math.abs(sum));}
  const lhs=certificate.factors.reduce((z,f)=>z*factor(f,x),scale);if(sum!==lhs)throw Error('polynomial discrepancy '+code);
 }return {evaluations:4096,summands:terms.length,maxAbsoluteIntermediate:maxAbs};
}
const cases=JSON.parse(fs.readFileSync(new URL('cubic-obstructions.json',import.meta.url),'utf8'));
const result=Object.fromEntries(cases.map(c=>[c.key,replayCertificate(decodeWord(c.representative),c.certificate)]));
console.log(JSON.stringify(result,null,2));
