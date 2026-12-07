"use strict";
function adapt(sources){
 const out={...sources},key="medium-primitive-54.js";let s=out[key];
 const before=" const c=[q(1)],p=[q(1)]",q3="if(k===3){const vv=min(q(1,2),power(finiteF,2));",q4="if(k===4)ec=min(ec,div(mul(q(3,2),rowSquare,power(finiteF,2)),N));";
 for(const x of [before,q3,q4])if(s.split(x).length!==2)throw Error("row budget marker");
 s=s.replace(before,`
 const M3data=require("./small-moment-rows51.json"),nn=BigInt(N);let signedCube=cubeUpperBound,averageRowSquare=mul(rowSquare,power(finiteF,2));
 for(const tier of M3data.results){if(!le(q(tier.low,1000),vmin)||!le(vmax,q(tier.high,1000)))continue;
  for(const cut of tier.cells){for(let i=0;i<M3data.shifts.length;i++){const t=BigInt(M3data.shifts[i]),raw=cut.prices[i][L];if(!Number.isSafeInteger(raw))throw Error("cubic objective");
   signedCube=min(signedCube,max(0,q(1000n*BigInt(cut.constant)+BigInt(raw)+t*BigInt(t>=0n?upper:lower)*BigInt(L),1000n*nn*nn*BigInt(M3data.unit))));}}
  const rows=[];let base=q(0),need=mul(N,power(finiteF,2)),valid=true;
  for(let i=0;i<N;i++){const j=Math.min(i,N-1-i),a=max(0,q(tier.L2[j][L],nn*BigInt(M3data.unit))),b=min(rowSquare,q(tier.H2[j][L],nn*BigInt(M3data.unit)));
   if(!le(a,b)){valid=false;break;}rows.push([add(a,b),sub(b,a)]);base=add(base,power(a,2));need=sub(need,a);}
  if(valid&&le(0,need)){rows.sort((a,b)=>le(a[0],b[0])?-1:1).reverse();for(const [slope,width]of rows){const w=min(need,width);base=add(base,mul(w,slope));need=sub(need,w);}
   averageRowSquare=min(averageRowSquare,div(base,N));}
 }
`+before).replace(q3,"if(k===3){ec=min(ec,div(mul(q(2,3),signedCube),N));const vv=min(q(1,2),power(finiteF,2));").replace(q4,q4+"if(k===4)ec=min(ec,div(mul(q(3,2),averageRowSquare),N));");
 out[key]=s;return out;
}module.exports={adapt};
