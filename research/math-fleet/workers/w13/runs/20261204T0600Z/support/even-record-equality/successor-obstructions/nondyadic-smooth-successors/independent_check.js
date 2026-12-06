const M=6126120n,q=85765681n,p=3063059n,a=(q-1n)/2n;
const minus=[5,13,41,29,37,89,53,61,137,337,397,281,157,181,197,409,661,1009,521,617,1021,1093,6733,421,937,953,2861,3529];
const plus=[97,769,401,113,2593,3169,3121,8161,17137,3697,18481,14561,24337,47521,7057,107713,118801,21169,101921,48049,199921,30577,77617,196561,39313,159937,27457,4798081];
function check(x){if(!x)throw Error('failed check');}
function prime(n){if(n<2n)return false;if(n%2n===0n)return n===2n;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n)return false;return true;}
function powmod(b,e,m){let z=1n;while(e){if(e&1n)z=z*b%m;b=b*b%m;e>>=1n;}return z;}
let u=a,v=0;while(u%2n===0n){u/=2n;v++;}
let m=u,tau_u=1;for(let d=3n;d*d<=m;d+=2n){let e=0;while(m%d===0n){m/=d;e++;}tau_u*=e+1;}if(m>1n)tau_u*=2;
check(prime(p)&&prime(q)&&p<q&&q%(2n*M)===1n&&(2n*p+2n)%M===0n);
check((2n*powmod(q,a,M)*p+2n*q)%M===0n);
for(const [sign,ps] of [[-1,minus],[1,plus]]){check(ps.length===28&&new Set(ps).size===28);for(const l of ps){const L=BigInt(l);check(prime(L)&&powmod(q,a,L)===(sign===-1?1n:L-1n));}}
const T=2n*q+2n,A=2n*p,lower=1n<<28n;check(A<2n*q&&lower>T+A);
let threshold_checks=0;for(let b=1;b<=20;b++)for(let B=1;B<=20;B++)for(let h=1;h<=30;h++)if(h*h>=b*B+3)for(const Q of [2n,1n<<BigInt(b)]){const P=Q**BigInt(B);check((1n<<BigInt(h*h))>2n*Q+2n+2n*P);threshold_checks++;}
const out={M,q,p,a,v,u,tau_u,T,A,lower,minus,plus,threshold_checks};console.log(JSON.stringify(out,(_,x)=>typeof x==='bigint'?Number(x):x));
