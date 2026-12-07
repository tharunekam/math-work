const assert=require('node:assert/strict');
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const mod=(a,m)=>((a%m)+m)%m;
const lcm=(a,b)=>a/gcd(a,b)*b;
function pow(a,e,m){let z=1n;a=mod(a,m);while(e>0n){if(e&1n)z=z*a%m;a=a*a%m;e>>=1n}return z}
function tau(n){let c=0;for(let i=1n;i*i<=n;i++)if(n%i===0n)c+=i*i===n?1:2;return c}
function prime(n){if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true}
function paired(n,L,knownTau){const cutoff=2*knownTau-3;const ties=[];for(let j=1;j<=cutoff;j++){const v=2*tau(gcd(n-BigInt(j),L));assert(v<=j+2);if(v===j+2)ties.push(j)}return {modulus:String(L),residue:String(mod(n,L)),cutoff,ties}}
const budget=[];for(let a=1;a<=12;a++)for(let b=1;b<=12;b++){if((a+1)*(b+1)<=13){assert(a+b<=6);if(a%2===0)assert(a+b<=5)}for(let c=2;c<=13;c++)if((a+1)*(b+1)*c<=13)budget.push([a,b,c])}
assert.deepEqual(budget,[[1,1,2],[1,1,3],[1,2,2],[2,1,2]]);
for(let u=2;u<=20000;u++){const U=BigInt(u),s=BigInt(Math.floor(Math.sqrt(u)));assert.equal(tau(U)<=3,prime(U)||(s*s===U&&prime(s)))}
const square_table={};for(const m of [8,3,5,7,13]){square_table[m]=[];for(let l=1;l<m;l++)if(gcd(BigInt(l),BigInt(m))===1n){for(let p=1;p<m;p++)if(gcd(BigInt(p),BigInt(m))===1n&&(11*l*p*p+11)%m===0){square_table[m].push(l);break}}}
assert.deepEqual(square_table,{8:[7],3:[2],5:[1,4],7:[3,5,6],13:[1,3,4,9,10,12]});
const W=360360n;let l=307141277n;const period=465585120n,L=[W,64n,17n,19n].reduce(lcm);assert(prime(l)&&gcd(l,period)===1n);for(const m of [32n,9n,5n,7n,11n,13n,17n,19n,6n,4n,10n,12n,16n,18n])assert(period%m===0n);
let n=mod(13n*pow(2n,l-1n,L)+2n*l-2n,L);assert(L===931170240n&&n===508467960n&&n%W===0n&&n%64n===56n&&n%17n===0n&&n%19n===11n);
assert(W===8n*9n*5n*7n*11n*13n&&L===64n*9n*5n*7n*11n*13n*17n*19n);
const first=paired(n,L,7*3*2**6); // 2^6, 3^2, and six other primes.
const nw=W*(11n*pow(W,l-2n,l)%l);assert(nw%W===0n&&nw%l===11n);const firstEll=paired(nw,W*l,4*3*2**5);
assert(13n*2n**28n>(11n*31n*29n)**2n&&13n*2n**16n>121n*17n**3n&&13n*30n**16n>11n*17n**5n);
l=88919n;const e=l-1n;assert(prime(l));const a=22056752936200711n,M=44400317789037210n,b=22000214058509619661n,N=42668705395264758810n,p=278012446430098172521n;
assert(M===2n*3n*5n*7n*121n*13n*17n*l*l&&N===M*961n&&gcd(a,M)===1n&&gcd(b,N)===1n&&b%M===a&&b%961n===903n&&p%N===b);
assert.deepEqual([2n,3n,5n,7n,121n,13n,17n,l*l].map(m=>a%m),[1n,1n,1n,1n,25n,1n,1n,3745001524n]);
const factors=[2n,3n,5n,7n,13n,17n,43n,997n,l,392857n];assert(factors.every(prime)&&4n*factors.reduce((x,y)=>x*y,1n)===p-1n);assert(pow(29n,p-1n,p)===1n&&factors.every(t=>gcd(pow(29n,(p-1n)/t,p)-1n,p)===1n));
const xmod=m=>mod(13n*pow(30n*p,e,m)+2n*l**4n-13n,m);const M0=[W,64n,17n].reduce(lcm),LL=M0*l;assert(M0===49008960n&&(xmod(M0)+11n)%M0===0n&&xmod(121n)===11n*l%121n&&xmod(l*l)===11n*l&&xmod(961n)===31n);
assert(LL===64n*9n*5n*7n*11n*13n*17n*l);
const second=paired((xmod(LL)+11n)%LL,LL,7*3*2**6);
const qres=[64n,9n,5n,7n,11n,13n,17n,l].map(m=>{const x=xmod(11n*l*m);assert(x%(11n*l)===0n);const q=x/(11n*l);assert(gcd(q,m)===1n);let found=false;for(let t=0n;t<m;t++)if(t*t%m===q){found=true;break}assert(found);return Number(q)});assert.deepEqual(qres,[25,1,1,4,1,1,15,1]);
// JavaScript enumerates integer object keys numerically; arrange the Python
// table in the same order for direct semantic comparison below.
console.log(JSON.stringify({budget,count_classification_checked:19999,square_table,prime_half:first,prime_half_exponent_sieve:firstEll,square_local:second,square_residues:qres,exact_31_valuation:1,prime_seeds:[String(307141277n),String(l),String(p)],lucas_base:29}));
