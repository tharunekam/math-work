function prothWitnessSearch(n,start,window,want,limit=5000){
 const N=2n**BigInt(n),small=[],mark=new Uint8Array(limit+1);for(let q=2;q<=limit;q++)if(!mark[q]){small.push(q);if(q*q<=limit)for(let w=q*q;w<=limit;w+=q)mark[w]=1}
 const mod=(a,p)=>(a%p+p)%p;function pm(a,k,p){let b=1;while(k){if(k%2)b=b*a%p;a=a*a%p;k=Math.floor(k/2)}return b}
 function pBig(a,k,p){let b=1n;for(;k;k>>=1n){if(k&1n)b=b*a%p;a=a*a%p}return b}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 function jac(a,n){let sign=1;a%=n;while(a){while(!(a&1n)){a>>=1n;let d=n%8n;if(d===3n||d===5n)sign=-sign}
 [a,n]=[n,a];if(a%4n===3n&&n%4n===3n)sign=-sign;a%=n}return n===1n?sign:0}
 function proveProth(p){for(const b of [3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n])if(jac(b,p)===-1){if(pBig(b,(p-1n)/2n,p)===p-1n)return String(b);return null}return null}
 function pock(p,r){const facts=[2n,r],bases=[];for(const q of facts){let found=false;for(let a=2n;a<25n;a++){if(pBig(a,p-1n,p)!==1n)return null;if(gcd(pBig(a,(p-1n)/q,p)-1n,p)===1n){bases.push(String(a));found=true;break}}if(!found)return null}return bases}
 const maxm=(BigInt(2*(start+window)+1)*N+1n),fib=[0n,1n];while(fib.at(-1)<=maxm*maxm+25n)fib.push(fib.at(-1)+fib.at(-2));const rows=[...new Set([...fib.filter((v,i)=>i>=2&&i%3===0).map(v=>String(2n-v)),...fib.filter((v,i)=>i>=2&&i%3!==0&&v<=maxm+10n).map(v=>String(9n-v*v)),...["6","4","2","-24","-54"]])].map(BigInt);
 function composite(x){for(const q of small.slice(0,80)){let b=BigInt(q);if(x>b&&x%b===0n)return ["factor",q]}
 for(let a of [2n,3n,5n,7n]){let u=x-1n,t=0;while(!(u&1n)){t++;u>>=1n}let v=pBig(a,u,x);if(v===1n||v===x-1n)continue;let skip=false;for(let j=1;j<t;j++){v=v*v%x;if(v===x-1n){skip=true;break}}if(!skip)return ["strong",Number(a)]}return null}
 const sieve=new Uint8Array(window);let count=0;for(const q of small){if(q===2)continue;const inv=pm(pm(2,n,q),q-2,q),two=(q+1)/2;const ks=[-inv,-8*inv];for(let x=0;x<q;x++)if(x*x%q===48%q)ks.push((x-1)*inv);
 for(let k of new Set(ks.map(z=>mod(z,q)))){let t=mod(mod((k-1)*two,q)-start%q,q);for(let i=t;i<window;i+=q)sieve[i]=1}}
 let survivors=0,primeM=0,dual=0,triples=0,results=[];for(let i=0;i<window;i++){if(sieve[i])continue;survivors++;const k=BigInt(2*(start+i)+1),m=k*N+1n,r=k*(N/8n)+1n,p=m*m-48n;if(k>=N/8n)throw Error("Proth range");
 const am=proveProth(m);if(!am)continue;primeM++;const ar=proveProth(r);if(!ar)continue;dual++;if(pBig(2n,p-1n,p)!==1n)continue;const ap=pock(p,r);if(!ap)continue;triples++;let rejections=[],pass=true;for(const d of rows){let z=m*m+d;if(z<3n||d===0n)continue;let c=composite(z);if(!c){pass=false;break}rejections.push([String(d),...c])}if(pass){results.push({n,k:String(k),m:String(m),r:String(r),p:String(p),m_proth:am,r_proth:ar,pocklington_bases:ap,known_factor:"8*r = m+7",original:[3,4],witnesses:[[10,3],[9,5]],axis_rejections:rejections});if(results.length>=want)break}}
 return {n,start,window,survivors,primeM,dual,triples,results}}

if(require.main===module)console.log(JSON.stringify(prothWitnessSearch(...process.argv.slice(2).map(Number))));
module.exports={prothWitnessSearch};
