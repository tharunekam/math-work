"use strict";
const {allFirstMinors}=require("./dense-first-minors");
const natural=require("./natural-normalized-21-169.json");
function verify(n){
 const {P,C}=allFirstMinors(n),N=BigInt(n),mass=Array(n).fill(0n);
 for(let i=0;i<n;i++){
  let sum=0n;
  for(let j=0;j<n;j++){const d=Math.abs(i-j),term=BigInt(d)*C[i][j];mass[d]+=term;sum+=term;}
  if(sum!==P)throw Error("row Laplace identity at "+i);
 }
 for(let j=0;j<n;j++){let sum=0n;for(let i=0;i<n;i++)sum+=BigInt(Math.abs(i-j))*C[i][j];if(sum!==P)throw Error("column Laplace identity at "+j);}
 if(P.toString()!==natural.rows.find(r=>r.order===n).permanent||mass.reduce((a,b)=>a+b,0n)!==N*P)throw Error("Euler identity "+n);
 return {order:n,permanent:String(P),weightedBandNumerators:mass.map(String)};
}
module.exports={verify};
if(require.main===module){const first=Number(process.argv[2]),last=Number(process.argv[3]||first),rows=[];for(let n=first;n<=last;n++)rows.push(verify(n));console.log(JSON.stringify(rows,null,2));}
