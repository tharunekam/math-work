const crypto=require('crypto');
const W=360360, mods=[8,9,5,7,11,13], odds=[5,7,11,13];
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
function modpow(b,e,m){let a=1n;b%=m;while(e){if(e&1n)a=a*b%m;b=b*b%m;e>>=1n}return a;}
function smallpow(b,e,m){return Number(modpow(BigInt(b),BigInt(e),BigInt(m)))}
function fixed(l,q,b){let k=2*(l*l-1);return mods.every(m=>(q*smallpow(b,l-1,m)+k)%m===0)}
let rows=[],counts={fixed_odd_3:0,fixed_odd_5:0,free_odd:0},units=0,mod5_class=0;
for(let a=1;a<W;a++){
 if(gcd(a,W)!==1)continue;
 units++;const l=a+W,k=2*(l*l-1),forced=odds.filter(p=>k%p===0);
 if(l*l%9!==1&&l*l%5===4)mod5_class++;
 let p=[];
 // Direct analytic classification, not multiplicative-pattern enumeration.
 if(forced.length===0&&l*l%9===1)p.push('free_odd');
 if(forced.length===1&&forced[0]===5){if(fixed(l,3,10))p.push('fixed_odd_3');if(fixed(l,5,6))p.push('fixed_odd_5')}
 if(p.length){rows.push([a,p]);p.forEach(x=>counts[x]++)}
}
const Q=10131543907n, ps=[17n,19n,23n,29n,31n,37n,41n];
function bgcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a;}
function check(ok){if(!ok)throw Error('certificate failed')}
function primeSmall(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
let seeds=[];
for(const [a,l,b,q] of [[2999n,13100430744243839n,10n,3n],[431n,15457595223470831n,6n,5n],[17n,235538132749937n,6n,75479n]]){
 check(l%BigInt(W)===a);check(ps.reduce((x,y)=>x*y,1n)===Q);check(Q*Q>l&&(l-1n)%Q===0n);
 for(const p of ps){check(primeSmall(p));const z=(a===17n&&p===17n)?3n:2n;check(modpow(z,l-1n,l)===1n);check(bgcd(modpow(z,(l-1n)/p,l)-1n,l)===1n)}
 check(primeSmall(q)&&bgcd(q,b)===1n);
 const k=2n*(l*l-1n),tau=2n*l*l;
 check((q*modpow(b,l-1n,BigInt(W))+k)%BigInt(W)===0n);
 check((l-1n)%2n===0n);check((1n<<256n)>tau+q);
 seeds.push({ell:l.toString(),q:q.toString(),base:b.toString(),budget:(tau+q).toString()});
}
const out={W,units,survives:rows.length,patterns:counts,mod5_class,row_sha256:crypto.createHash('sha256').update(JSON.stringify(rows)).digest('hex'),seeds};
console.log(JSON.stringify(out));
