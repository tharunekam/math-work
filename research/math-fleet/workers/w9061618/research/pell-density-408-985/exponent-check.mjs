// Check the exact integer arithmetic controlling the concrete mixed-radix construction.
const A=408n,B=985n,E=B-A,D=3n*A-B,K=10000000n,T=B*E;
if(B*B-2n*A*B-A*A!==1n || A*E-B*D!==1n || 2n*(A*E+A*A)!==B*(E+D))throw Error('incorrect Pell or period identity');
let minSlack=null,maxSlack=null,firstSharp=null;
for(let X=1n;X<=T;X++){
  const Y=(A*X-1n)/E, cost=2n*(A*X/B+A*Y/B), cap=X+D*X/E;
  if(!(E*Y<A*X && A*X<=E*(Y+1n) && cost<=cap))throw Error('collision exponent failure');
  const slack=Number(cap-cost);
  if(minSlack===null||slack<minSlack)minSlack=slack;
  if(maxSlack===null||slack>maxSlack)maxSlack=slack;
  if(slack===0&&firstSharp===null)firstSharp=String(X);
}
// X -> X+B*E increases Y by A*B, hence both exponents rise by B*(E+D).
// k>=K gives k²/T >= (K/T)*k, more than the 6k+6 loss for two height sums and rounding.
if(K<7n*T || K<6n)throw Error('height threshold does not absorb all losses');
const result={label_fraction:[String(A),String(B)],deletion_fraction:[String(D),String(E)],exponent_gap:'1/'+T,integer_period:String(T),all_representatives_checked:Number(T),minimum_floor_slack:minSlack,maximum_floor_slack:maxSlack,first_equality:firstSharp,height_threshold:String(K),new_endpoint:[String(5n*A),String(4n*A+3n*B-1n)],boundary:[String(3n*A),String(3n*B-1n)]};
console.log(JSON.stringify(result,null,2));
