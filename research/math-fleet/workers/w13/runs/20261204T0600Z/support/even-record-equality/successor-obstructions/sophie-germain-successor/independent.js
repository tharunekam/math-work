const M=14249952072804127680n,p0=10671263697533255041n,N=11600312724381981600n,p=281420353080811680961n,D=2465390915n;
const fac=[[2n,6],[3n,2],[5n,1],[7n,1],[11n,1],[13n,1],[17n,1],[19n,4],[83n,1],[26881n,1]];
const check=(x)=>{if(!x)throw Error('failed')};const mod=(x,m)=>(x%m+m)%m;
function gcd(a,b){a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a}
function pow(a,k,m){let x=1n;while(k){if(k&1n)x=x*a%m;a=a*a%m;k>>=1n}return x}
function trial(p){if(p<2n)return false;for(let k=2n;k*k<=p;k++)if(p%k===0n)return false;return true}
function clipped(z){let t=1;for(const [q,e] of fac){let f=0;while(f<e&&z%q===0n){z/=q;f++}t*=f+1}return t}
check(fac.reduce((a,[q,e])=>a*q**BigInt(e),1n)===M&&fac.every(([q,e])=>trial(q)));
check(gcd(p0,M)===1n&&p===p0+19n*M&&mod(332n*(19n*p0)**4n+148n,M)===N);
check(N%360360n===0n&&N%17n===14n&&N%64n===32n);
check(gcd(N-65n,M)===D&&clipped(N-65n)===32);
for(const x of [p0,p]){const u=19n*x,A=2n*u*u-2n*u+1n,B=2n*u*u+2n*u+1n;check(83n*A*B===332n*u**4n+83n);check((83n*A)%145022995n===0n&&B%17n===0n&&gcd(83n*A,B)===1n);if(x===p)check(A>D*D&&B>D*D)}
const cert=[{m:'3871629001',a:26,factors:[[2,3],[3,2],[5,3],[277,1],[1553,1]]},{m:String(p),a:23,factors:[[2,6],[3,1],[5,1],[7,1],[19,4],[83,1],[3871629001,1]]}];
const primes=new Set();for(const c of cert){const m=BigInt(c.m),a=BigInt(c.a);check(c.factors.reduce((x,[q,e])=>x*BigInt(q)**BigInt(e),1n)===m-1n);check(pow(a,m-1n,m)===1n);for(const [v,e] of c.factors){const q=BigInt(v);check(primes.has(String(q))||trial(q));check(gcd(pow(a,(m-1n)/q,m)-1n,m)===1n)}primes.add(c.m)}
const T=clipped(0n);let failures=[],ties=[],hist={};for(let h=1;h<=2*T;h++){const v=2*clipped(N-BigInt(h));if(v>h+2)failures.push(h);if(v===h+2)ties.push(h);hist[v]=(hist[v]||0)+1}check(!failures.length&&ties.every(h=>h<148));check(p>BigInt(10*T));
console.log(JSON.stringify({M:String(M),p0:String(p0),N:String(N),p:String(p),D:String(D),tau_M:T,tau_D:clipped(N-65n),paired_cases:2*T,failures,ties,adaptive_tail_bound:10*T,shift:65,budget:67,actual_lower:128,cert,hist}));
