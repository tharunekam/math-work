// Replay the integral scale exponents and the exact arithmetic margins.
import assert from "node:assert/strict";
function gcd(a,b) {return b ? gcd(b,a%b) : a;}
function fraction(a,b) {const g=gcd(a,b); return [a/g,b/g];}
function add([a,b],[c,d]) {return fraction(a*d+c*b,b*d);}
function times([a,b],[c,d]) {return fraction(a*c,b*d);}
let largestSlack=0n;
for(let m=3;m<=1536;m++){
  let tail=0n;
  for(let j=2;j<m;j++){
    const order=j<3 ? 1 : 2+Math.floor((j-1)/2);
    tail+=BigInt(2*order)*(1n<<BigInt(m-j));
  }
  const slack=13n*(1n<<BigInt(m))-6n*tail;
  assert(slack>=0n);
  if(slack>largestSlack)largestSlack=slack;
}
const top=fraction(49n**3n*200n,50n**3n*6n*99n);
const rest=fraction(486n,256n*53n);
const total=add(times([3n,1n],top),rest);
const margin=add([99n,100n],[-total[0],total[1]]);
assert(total[0]*100n<99n*total[1]);
assert(2n**78n>100n**6n*2n**32n);
assert(2n**15n*(2n**512n)**5n==2n**2575n);
console.log(JSON.stringify({exponents_checked:[3,1536],maximum_slack:String(largestSlack),
  error:total.map(String),margin:margin.map(String),large_threshold:"2^512",
  large_bound:"2^14*x^10",uniform_bound:"2^2575*x^10",
  scope:"Finite integer and rational arithmetic. Universal source verification is recorded separately."},null,2));
