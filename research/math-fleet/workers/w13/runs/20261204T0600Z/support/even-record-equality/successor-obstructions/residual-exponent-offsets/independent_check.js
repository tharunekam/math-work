function compute() {
 const assert=(b)=>{if(!b)throw Error("check failed")};
 const prime=(x)=>{if(x<2||x%2===0)return x===2;for(let j=3;j*j<=x;j+=2)if(x%j===0)return false;return true};
 const pow=(a,b,m)=>{let c=1n;for(a%=m;b>0n;b>>=1n){if(b&1n)c=c*a%m;a=a*a%m}return c};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const tau=(n)=>{let out=1n;for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){let e=1n;while(n%p===0n){n/=p;e++}out*=e}return n>1n?2n*out:out};
 const W=360360n,P=67567n,Q=47n,D=8n*W*17n*19n*23n*29n*31n,A=16n*P,B=P*Q*Q,T=5n*(D+2n)*(2n*D+1n);
 assert(prime(Number(P))&&prime(Number(Q))&&gcd(D+1n,2n*D)===1n);
 for(const [m,v] of [[W,0n],[64n,56n],[17n,16n]])assert((A*pow(B,D,m)+T-2n)%m===v);
 assert(T>A+2n&&2n**92n>T+A);
 let ds=[1n];for(const [p,e] of [[2n,7],[3n,2],...[5,7,11,13,17,19,23,29,31].map(x=>[BigInt(x),1])]){const old=ds;ds=[];for(const y of old)for(let j=0;j<=e;j++)ds.push(y*p**BigInt(j))}
 ds.sort((x,y)=>x<y?-1:x>y?1:0);
 let minus=[],plus=[];for(const d of ds){const p=d+1n;if(p===2n||p>1000000000n||p===P||p===Q||!prime(Number(p)))continue;const z=pow(B,D,p);if(z===1n&&minus.length<92)minus.push(Number(p));if(z===p-1n&&plus.length<92)plus.push(Number(p));if(minus.length===92&&plus.length===92)break}
 assert(new Set(minus).size===92&&new Set(plus).size===92);
 let small_neighbor_checks=0;for(const b of [3n,5n,7n,9n,15n])for(const a of [1n,2n,4n])for(const c of [1n,b%3n===0n?3n:b,b])for(const e of [1n,11n,13n])for(const d of [2n,4n,6n,8n]){
 assert(gcd(b,e)===1n);let u=d,v=0n;while(u%2n===0n){v++;u/=2n}
 const aa=2n**a*c*e,r=aa*b**d;
 assert(tau(r-aa)>=(a+v+3n)*tau(c)*2n**(tau(d)-2n));assert(tau(r+aa)>=(a+2n)*tau(c)*2n**tau(u));small_neighbor_checks++;
 }
 let family_threshold_checks=0;for(let s=2n;s<=101n;s++){const h=s+3n,d=8n*W*17n**h*19n**h;let tt=5n*(d+2n);for(let i=2n;i<=s;i++)tt*=i*d+1n;assert(gcd(d+1n,2n*d)===1n&&tt>A+2n);for(const [m,v] of [[W,0n],[64n,56n],[17n,16n]])assert((A+tt-2n)%m===v);assert(2n**(48n*(h+1n)**2n)>tt+A);family_threshold_checks++}
 return {D:String(D),B:String(B),T:String(T),A:String(A),lower_bound:String(2n**92n),minus,plus,small_neighbor_checks,family_threshold_checks};
}
