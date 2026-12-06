"use strict";
function verify(certificate) {
  const T=certificate.period, signs=certificate.geometric_ratios_weights_2_to_9;
  if(T!==10080 || signs.length!==8 || signs.some(v=>Math.abs(v)!==1)) throw Error("invalid weights");
  const A=Array.from(certificate.first_row_period,v=>v==="+"?1n:v==="-"?-1n:0n);
  if(A.length!==T || A[0]!==1n || A.some(v=>!v)) throw Error("invalid first row");
  const code={a:-2n,b:-1n,"0":0n,c:1n,d:2n};
  const P=Array.from(certificate.product_numerator,v=>code[v]);
  if(P.length!==T-44 || P[0]!==1n || P.some(v=>typeof v!=="bigint")) throw Error("invalid numerator");
  let multiplied=P.slice();
  for(let w=2;w<=9;w++){
    const next=Array(multiplied.length+w).fill(0n),s=BigInt(signs[w-2]);
    for(let j=0;j<multiplied.length;j++){next[j]+=multiplied[j];next[j+w]-=s*multiplied[j];}
    multiplied=next;
  }
  if(multiplied.length!==T || multiplied.some((v,n)=>v!==A[n])) throw Error("polynomial identity failed");
  function rawCoefficient(n){return A[n%T];}
  const full=Array.from({length:2*T},(_,n)=>rawCoefficient(n));
  for(let w=2;w<=9;w++){
    const s=BigInt(signs[w-2]);for(let n=w;n<full.length;n++)full[n]+=s*full[n-w];
  }
  const counts=Array(5).fill(0);
  for(let n=0;n<full.length;n++){
    const v=full[n],expected=P[n%T]??0n;
    if(v!==expected || v < -2n || v>2n)throw Error("raw factors failed");
    if(n<T)counts[Number(v)+2]++;
  }
  return {period:T,numerator_degree:P.length-1,coefficient_values:[-2,-1,0,1,2],
    counts_per_period:counts,first_absolute_two:full.findIndex(v=>v===-2n||v===2n),
    raw_product_checked_through:full.length-1};
}
if(require.main===module){
  const fs=require("node:fs");
  console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
}
module.exports={verify};
