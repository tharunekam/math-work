function verifySparseBoxCertificate(packet){
 const weighted=packet.selected.map(row=>{
   if(!Number.isSafeInteger(row.multiplier)||row.multiplier<0||!Number.isSafeInteger(row.rhs))throw Error("nonintegral row");
   const entries=new Map();
   for(const [j,c]of row.terms){
     if(!Number.isSafeInteger(c)||!Number.isInteger(j)||j<0||j>=packet.variables||entries.has(j))throw Error("invalid sparse coordinate");
     entries.set(j,BigInt(c));
   }
   return {weight:BigInt(row.multiplier),bound:BigInt(row.rhs),entries};
 });
 let lower=0n,negative=0;
 for(let j=0;j<packet.variables;j++){
   const coefficient=weighted.reduce((sum,row)=>sum+row.weight*(row.entries.get(j)||0n),0n);
   if(coefficient<0n){lower+=coefficient;negative++;}
 }
 const rhs=weighted.reduce((value,row)=>value+row.weight*row.bound,0n);
 if(lower<=rhs)throw Error("certificate has no strict contradiction");
 return {rows:weighted.length,variables:packet.variables,negative_coefficients:negative,lower:String(lower),rhs:String(rhs),gap:String(lower-rhs)};
}
module.exports=verifySparseBoxCertificate;
