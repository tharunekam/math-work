function progressionResidues(h, multiplier, residual) {
 const n=BigInt(residual), limit=h*multiplier;
 if(!Number.isSafeInteger(limit)||h<2||multiplier<2)throw Error('unsafe cutoff');
 const output=[];
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 for(const sign of [-1,1]){
  const stride=sign<0?h:2*h, top=Math.floor((limit-sign)/stride);
  let merged=1n;
  for(let i=1;i<=top;){
   const end=Math.min(i+47,top);let partial=1n;
   for(;i<=end;i++) partial*=BigInt(stride*i+sign);
   merged=merged*(partial%n)%n;
  }
  output.push({sign,count:top,cutoff:limit,remainder:String(merged),gcd:String(gcd(merged,n))});
 }
 return output;
}
export {progressionResidues};
