// Rational specializations with arbitrary positive or negative odd discrete order.
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b]}return a}
function ord(a,p){if(a===0n)return Infinity;let r=0;while(a%p===0n){a/=p;r++}return r}
function test(){
 const receipt={primes:[2,3,5,7,11],odd_orders:[-5,-3,-1,1,3,5],normalized_h:0,norm_one_checks:0,
  negative_orders_checks:0,dyadic_checks:0,least_nonzero_vanishing_order:null};
 for(const pi of receipt.primes){const p=BigInt(pi);let parameters=[];
  for(let n=-12;n<=12;n++)for(let d=1;d<=12;d++)if(gcd(BigInt(n),BigInt(d))===1n)
    parameters.push([BigInt(n),BigInt(d)]);
  for(const order of receipt.odd_orders)for(let c=1;c<=8;c++)for(let f=1;f<=8;f++){
   if(gcd(BigInt(c),BigInt(f))!==1n||c%pi===0||f%pi===0)continue;
   const H=BigInt(c)*(order>0?p**BigInt(order):1n),J=BigInt(f)*(order<0?p**BigInt(-order):1n);
   receipt.normalized_h++;
   for(const [n,d] of parameters){
    // x=(J d²−H n²)/(J d²+H n²), y=2Jnd/(J d²+H n²), h=H/J.
    const X=J*d*d-H*n*n,Y=2n*J*n*d,Z=J*d*d+H*n*n;
    if(J*X*X+H*Y*Y!==J*Z*Z)throw Error('norm identity');
    const a=ord(X,p)-ord(Z,p),b=order+2*(ord(Y,p)-ord(Z,p));
    if(a!==0||b<=0)throw Error('valuation obstruction');
    receipt.norm_one_checks++;
    if(order<0)receipt.negative_orders_checks++;
    if(pi===2)receipt.dyadic_checks++;
    if(b!==Infinity)receipt.least_nonzero_vanishing_order=receipt.least_nonzero_vanishing_order===null?b:Math.min(receipt.least_nonzero_vanishing_order,b);
   }
  }
 }
 return receipt
}
console.log(JSON.stringify(test(),null,2));
