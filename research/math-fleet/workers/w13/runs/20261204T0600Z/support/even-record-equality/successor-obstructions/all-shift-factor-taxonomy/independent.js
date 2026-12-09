const fs=require('fs'), assert=require('assert/strict');
const J=1440,LIM=5761,PROFILE=JSON.parse(fs.readFileSync('profile.json','utf8'));
const EXTRA={9209:5372,9221:3842,9227:769,9239:8469};
const sieve=new Uint8Array(9240);for(let p=2;p*p<sieve.length;p++)if(!sieve[p])for(let k=p*p;k<sieve.length;k+=p)sieve[k]=1;
const primes=Array.from({length:LIM-1},(_,i)=>i+2).filter(p=>!sieve[p]);
const N=x=>452n*(504n*x*x+1n)**2n+52n;
const exp=l=>l===2?14:l===3?8:[5,7,11,13].includes(l)?5:l<=LIM?3:2;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function valid(l,x){const p=BigInt(l),y=504n*x*x+1n;return x%p!==0n&&(252n*x*x+1n)%p!==0n&&(l===13?y%13n===0n&&y%169n!==0n:y%p!==0n)&&N(x)%gcd(p**BigInt(exp(l)),360360n)===0n&&(l!==17||N(x)%17n===13n);}
const rows=[];for(const l of primes){let x=PROFILE[l];if(l>J){for(x=1;x<l;x++){const a=N(BigInt(x))%BigInt(l);if(valid(l,BigInt(x))&&(a===0n||a>BigInt(J)))break;}assert(x<l);}rows.push([l,BigInt(x)]);}
for(const [l,x] of Object.entries(EXTRA)){assert(!sieve[+l]&&+l>9205);rows.push([+l,BigInt(x)]);}
const cores=Array(J+1).fill(1),groups=[1n,1n,1n,1n],fac=[[],[],[],[]];
for(const [l,x] of rows){const p=BigInt(l),e=exp(l),q=p**BigInt(e),n=N(x);assert(x>0n&&x<q&&valid(l,x));
 function val(z){let a=0;for(let k=p;z%k===0n&&a<e;k*=p)a++;assert(a<e);return a;}
 for(let j=1;j<=J;j++){const a=val(n-BigInt(j));if(j===52)assert.equal(a,({2:2,13:2,113:1})[l]??0);if(j===504)assert.equal(a,({2:6,3:2,7:1,113:1})[l]??0);cores[j]*=a+1;}
 const a=val(n-9205n);if(a){const z=[12n*x-1n,7n*(12n*x+1n),1008n*x*x+11n,113n],ids=z.map((v,i)=>v%p===0n?i:-1).filter(i=>i>=0);assert.equal(ids.length,1);const i=ids[0];assert.equal(val(z[i]),a);groups[i]*=p**BigInt(a);fac[i].push([l,a]);}}
const counts=cores.map((v,j)=>j===0?0:v*(j===52?3:j===504?6:[165,1069].includes(j)?4:2));
for(let j=1;j<=J;j++)assert(counts[j]<=j+(j>52?1:2));assert.equal(counts[52],54);assert.equal(counts[504],504);assert.equal(PROFILE[7]%7,4);assert.equal(PROFILE[113]%113,1);
const T=fac.map(f=>f.reduce((a,[p,e])=>a*(e+1),1)),D=groups.reduce((a,b)=>a*b,1n),tau=T.reduce((a,b)=>a*b,1);assert.deepEqual(T,[16,12,4,2]);assert(2*tau<=9207&&8*tau>9207);
const [A,B,C]=groups,large=x=>A*A<12n*x-1n&&B*B<7n*(12n*x+1n)&&C*C<1008n*x*x+11n;let lo=0n,hi=D;while(hi-lo>1n){const m=(hi+lo)/2n;if(large(m))hi=m;else lo=m;}assert(large(hi)&&!large(hi-1n));
console.log(JSON.stringify({prime_powers:rows.length,checks:rows.length*J,selected_counts:[52,165,504,1069,1080,1440].map(j=>counts[j]),minimum_earlier_slack:Math.min(...counts.slice(53).map((v,i)=>i+54-v)),target_factors:fac,groups:groups.map(String),tau_groups:T,D:String(D),tau_D:tau,paired_bound:2*tau,separated_bound:8*tau,threshold:String(hi)}));
