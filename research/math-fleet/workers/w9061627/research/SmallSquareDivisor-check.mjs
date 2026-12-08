// Exhaust the indicated prime and first-denominator box with exact integer arithmetic.
function divisorsOfSquare(n) {
  let rest=n;
  let divisors=[1];
  for(let f=2;f*f<=rest;f++){
    let e=0;
    while(rest%f===0){rest/=f;e++;}
    if(e){
      const prior=divisors.slice();
      let power=1;
      for(let i=1;i<=2*e;i++){power*=f; for(const d of prior)divisors.push(d*power);}
    }
  }
  if(rest>1){
    const prior=divisors.slice();
    for(const d of prior)divisors.push(d*rest,d*rest*rest);
  }
  return divisors;
}
function prime(n){for(let f=2;f*f<=n;f++)if(n%f===0)return false;return n>=2;}
const bound=1000; const histogram=Array(8).fill(0);
let tested=0,soluble=0,testedBig=0,testedSmall=0;
for(let p=7;p<=bound;p++)if(prime(p))for(let x=Math.floor(p/5)+1;5*x<=3*p;x++){
  tested++;
  const r=5*x-p, D=p*x;
  if(!Number.isSafeInteger(D*D))throw Error("numeric range exceeded");
  const big=divisorsOfSquare(D);
  const small=divisorsOfSquare(x).filter(d=>d<=x);
  testedBig+=big.length; testedSmall+=small.length;
  const full=big.some(d=>(D+d)%r===0);
  let checks=0;
  for(const d of small){
    if((x+d)%r===0)checks|=1;
    if((D+d)%r===0)checks|=2;
    if((x+p*d)%r===0)checks|=4;
  }
  if(full!==Boolean(checks))throw Error(JSON.stringify({p,x,r,full,checks}));
  if(full)soluble++;
  histogram[checks]++;
}
const result={max_prime_denominator:bound,fixed_p_x_pairs:tested,soluble_pairs:soluble,full_divisors:testedBig,
  reduced_divisors:testedSmall,histogram_order:"bit 0: r divides x+d; bit 1: r divides px+d; bit 2: r divides x+pd",
  histogram:histogram};
console.log(JSON.stringify(result,null,2));
