// Rational endpoint budgets at and beyond the true register floor.
function replay(){
  let exact=0,worst=0;
  for(let d=32n;d<=255n;d++){for(let r=1n;r<=7n;r++){let X=d*d*r,T=X*X,M=3n*T*X,B=24576n;
    // theta=1/d, and B*X^3=8192*M. Clear denominator d*T.
    let left=M*d+B*(2n*d+X)*T,right=M*T;if(left>right)throw Error('short mass');
    let k=Number(left*100000000n/right);worst=Math.max(worst,k);exact++;}}
  return {exact,max_scaled_ratio:worst,denominator:100000000};
}
console.log(JSON.stringify(replay()));
