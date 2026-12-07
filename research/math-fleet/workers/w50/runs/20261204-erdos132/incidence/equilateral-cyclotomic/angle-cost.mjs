// Integer-only check of the small-order part of the angle-cost bound.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const exceptional=[];
let minimum=1,count=0;
for(let n=2;n<=5184;n++){
  let primitive=0,outer=0;
  for(let j=1;j<n;j++)if(gcd(j,n)===1){
    primitive++;
    if(3*j<=n||3*j>=2*n)outer++;
  }
  if(n>2&&2*outer<primitive)throw Error("angle-density violation at "+n);
  if(2*outer<=primitive)exceptional.push([n,outer,primitive]);
  if(n>2)minimum=Math.min(minimum,outer/primitive);
  count++;
}
console.log(JSON.stringify({ordersChecked:count,threshold:5184,minimumAmongOrdersAboveTwo:minimum,exceptional},null,2));
