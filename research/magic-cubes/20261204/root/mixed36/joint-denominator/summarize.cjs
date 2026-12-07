const a=require("./primary.json"),b=require("./independent.json"),cfg=require("./inputs.json");
const triple=[[0,0,0,0,0,0],[1,0,1,0,1,0],[0,1,0,1,0,1]],key=xs=>xs.map(x=>x.join()).sort().join("|"),gcd=(x,y)=>y?gcd(y,x%y):x;
let M=12n; // independently established by the sibling coupled-mw-base package.
if(a.length!==b.length||a.length!==cfg.length)throw Error("incomplete run");
for(let i=0;i<a.length;i++){if(a[i].M!==b[i].M||a[i].M!==cfg[i].base*cfg[i].L||key(a[i].found)!==key(triple)||key(b[i].result)!==key(triple))throw Error("wrong support");const m=BigInt(a[i].M);M=M/gcd(M,m)*m;}
const digits=(125n*(M-1n)**2n-1000n)*10n/2303n+1n;
console.log(JSON.stringify({components:a.length,composite_modulus:String(M),prime_checks:cfg.reduce((n,r)=>n+r.primes.length,0),largest_prime:Math.max(...cfg.flatMap(r=>r.primes)),common_classes:a[0].found,decimal_digit_lower_bound:String(digits),natural_log_of_ten_upper_bound:"2.303"},null,2));
