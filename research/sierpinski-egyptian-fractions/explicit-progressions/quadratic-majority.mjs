function gcd(a,b){return b?gcd(b,a%b):a}
function divisors(n){const out=[];for(let j=1;j*j<=n;j++)if(n%j===0){out.push(j);if(j*j!==n)out.push(n/j)}return out.sort((a,b)=>a-b)}
function powMod(a,n,q){let b=1;while(n){if(n%2)b=b*a%q;a=a*a%q;n=Math.floor(n/2)}return b}
function sqrtPrime(a,q){a=(a%q+q)%q;if(a===0)return 0;if(powMod(a,(q-1)/2,q)!==1)return null;let s=0,t=q-1;while(t%2===0){s++;t/=2}if(s===1)return powMod(a,(q+1)/4,q);let z=2;while(powMod(z,(q-1)/2,q)!==q-1)z++;let c=powMod(z,t,q),x=powMod(a,(t+1)/2,q),y=powMod(a,t,q),m=s;while(y!==1){let i=0,w=y;while(w!==1&&i<m){w=w*w%q;i++}if(i===m)throw Error('Tonelli invariant');const b=powMod(c,2**(m-i-1),q);x=x*b%q;c=b*b%q;y=y*c%q;m=i}return x}
function census(limit){const sieve=new Uint8Array(limit+1),out=[];for(let k=2;k*k<=limit;k++)if(!sieve[k])for(let j=k*k;j<=limit;j+=k)sieve[j]=1;for(let q=129;q<=limit;q+=5){if(sieve[q])continue;const roots=new Map();for(const t of divisors(gcd(55692,(q+1)/5))){const r=sqrtPrime(-5*t,q);if(r===null)continue;if((r*r+5*t)%q)throw Error('invalid root');roots.set(r,t);roots.set(q-r,t)}if(roots.size)out.push([q,[...roots.entries()].sort((a,b)=>a[0]-b[0])])}return out}
const groups=census(64609).filter(([q])=>q!==509);
let total=1n,uncovered=1n;
for(const [q,rows] of groups){total*=BigInt(q);uncovered*=BigInt(q-rows.length);}
if(2n*uncovered>=total)throw Error("majority not attained");
console.log(JSON.stringify({moduli:groups.length,roots:groups.reduce((n,g)=>n+g[1].length,0),largest:groups.at(-1)[0],coverage_trillionths:String(1000000000000n*(total-uncovered)/total)}));
