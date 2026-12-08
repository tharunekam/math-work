const l=220960623733252691n, ps=[2n,5n,7n,37n,41n,247729n,8399519n], W=360360n,M=21895071438240n,D=131072n;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function pow(a,b,m){let r=1n;a%=m;for(;b;b>>=1n,a=a*a%m)if(b&1n)r=r*a%m;return r}
function prime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
function check(x){if(!x)throw Error('failed')}
check(ps.every(prime));check(ps.reduce((a,b)=>a*b,1n)===l-1n);check(pow(6n,l-1n,l)===1n);check(ps.every(p=>gcd(pow(6n,(l-1n)/p,l)-1n,l)===1n));
function nmod(m){return (3n*pow(70n*l,l-1n,m)+2n*pow(l,4n,m)-2n+m)%m}
check(nmod(W)===0n);check(nmod(M)===13910094918720n);check(nmod(D)===32n);check(pow(l,4n,65536n)===17n);
const factors=[2n,3n,5n,7n,11n,13n,17n,19n,31n,37n,41n];function tau(x){let a=1n;for(let p of factors){let e=1n;while(x%p===0n){x/=p;e++}a*=e}check(x===1n);return a}
for(let j=1n;j<=18429n;j++)check(2n*tau(gcd(nmod(M)-j,M))<=j+2n);
console.log('Lucas certificate, wheel, full 18429-shift sieve, and dyadic obstruction passed');
