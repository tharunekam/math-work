// Independent integer and rational check for the ninth-power constants.
import assert from "node:assert/strict";
const gcd=(a,b)=>b ? gcd(b,a%b) : a;
function ratio(a,b) { const g=gcd(a,b);return [a/g,b/g]; }
const add=([a,b],[c,d])=>ratio(a*d+b*c,b*d);
const first=ratio(3n*49n**3n*200n,50n**3n*6n*99n);
const middle=ratio(2n*49n**5n,40n*50n**5n);
const tail=ratio(2n*81n*9n,256n*56n*53n);
const total=add(add(first,middle),tail);
const margin=add([511n,512n],[-total[0],total[1]]);
assert(margin[0]>0n);
let minimum;
for(let m=5;m<=1536;m++){
  let tail=0n;
  for(let j=2;j<m;j++){
    const rank=j<3?2:j<5?4:4+2*Math.floor((j-1)/2);
    tail+=BigInt(rank)*(1n<<BigInt(m-j));
  }
  const slack=43n*(1n<<BigInt(m))-24n*tail;
  assert(slack>=0n);
  if(minimum===undefined||slack<minimum)minimum=slack;
}
for(let t=0n;t<=1536n;t++){
  const a=((t+4n)*(t+6n))**3n;
  const b=(t+1n)*(t+5n)**3n*(t+7n)**2n;
  assert(a-b===7699n+5730n*t+1593n*t**2n+196n*t**3n+9n*t**4n);
}
assert(108n**8n<2n**58n);
assert(2n**15n*(2n**512n)**6n===2n**3087n);
assert(2n**14n*(2n**2048n)<=2n**3087n);
console.log(JSON.stringify({relative_loss:total.map(String),margin:margin.map(String),
  exponent_range:[5,1536],minimum_integer_scale_slack:String(minimum),
  paired_polynomial_tests:1537,one_hundred_eight_to_eight:String(108n**8n),
  two_to_fifty_eight:String(2n**58n),large_bound:"2^16*x^9",uniform_bound:"2^3087*x^9",
  full_lean_acceptance:false},null,2));
