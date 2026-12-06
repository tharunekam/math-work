'use strict';
const {firstZeroFormula}=require('../first-zero-lrat/search.cjs');
function crossedFormula(orientation=0,{countCap=12,original69=false,pure133=false,originalBounds=true}={}){
  if(![0,1].includes(orientation)||countCap!==12)throw Error('unsupported parameter');
  const rows=[];for(let d=1;2*d<278;d++)for(let a=0;a+2*d<278;a++)rows.push([-(a+1),-(a+d+1),-(a+2*d+1)]);
  for(let d=1;16*d<278;d++)for(let a=0;a+16*d<278;a++)rows.push(Array.from({length:17},(_,j)=>1+a+j*d));
  function add(q){const l=[...new Set(q)];if(!l.some(v=>l.includes(-v)))rows.push(l)}
  for(const e of[0,1]){
    const cv=l=>Math.sign(l)*(Math.abs(l)<=139?2*(Math.abs(l)-1)+e+1:278+e*1812+(Math.abs(l)-139));
    const f=firstZeroFormula(1,true),keep=new Set(['prefix-up','increment','prefix-down','predecessor','window','true','false','at-most-twelve']);for(let j=0;j<f.rows.length;j++)if(keep.has(f.types[j]))add(f.rows[j].map(cv));
    const gate=(i,k)=>k===0?1950:i===0?1951:140+(i-1)*13+k-1;add([cv(gate(139,12))]);
    for(const [w,b]of [...(original69?[[69,5]]:[]),...(pure133?[[133,11]]:[])])for(let s=0;s+w<=139;s++)for(let k=0;k<=12;k++)add([-gate(s,k),k+b<=13?gate(s+w,k+b):1951].map(cv));
  }
  const blue=[];for(let i=0;i<17;i++)if(i%2!==orientation)blue.push(i);for(let i=261;i<278;i++)if(i%2===orientation)blue.push(i);if(originalBounds)blue.push(276,277);
  for(const i of new Set(blue))add([-1-i]);
  return{rows,variables:3902,blue:[...new Set(blue)].sort((a,b)=>a-b)}
}
module.exports={crossedFormula};
