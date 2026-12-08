function replaySharp(){
const primes=[];const limit=5000;
const composite=new Uint8Array(10*limit+3);
for(let p=2;p<composite.length;p++)if(!composite[p]){primes.push(p);if(p*p<composite.length)for(let j=p*p;j<composite.length;j+=p)composite[j]=1}
const squareFree=x=>{for(const p of primes){if(p*p>x)break;if(x%(p*p)===0)return false}return true};
const N=([x,y])=>x*x+y*y, M=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], scale=(a,[x,y])=>[a*x,a*y];
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const dot=([x,y],[u,v])=>x*u+y*v;
let count=0,checked=0;const hist={};
for(let j=1;j<=limit;j++){
const k=BigInt(j), W=100n*k*k+1n,D=50n*k*k+10n*k+1n;
if(!squareFree(Number(W))||!squareFree(Number(D)))continue;
const w=[10n*k,1n],barw=[10n*k,-1n],delta=[5n*k,5n*k+1n],a=M(delta,barw);
const A=[a,scale(2n,a),scale(3n,a),[-a[1],a[0]],[a[1],-a[0]]];
const B=[M(delta,[w[0]+W,w[1]]),M(delta,[w[0]-W,w[1]]),scale(-1n,a),scale(-2n,a),M(w,[delta[0],-delta[1]])];
if(new Set([...A,...B].map(z=>z.join(","))).size!==10)throw Error("overlap");
const pal=new Set();let g=0n;
for(const x of A)for(const y of B){
const d=N(x)+N(y)-2n*dot(x,y);if(d<=0n)throw Error("nonpositive");pal.add(d);g=gcd(g,d);checked++;
}
if(g!==1n||N(a)+N(B[0])-2n*dot(a,B[0])!==D*(W*W+4n)||N(a)+N(B[1])-2n*dot(a,B[1])!==D*(W*W+4n))throw Error("sharpness witness");
if(gcd(W,D)!==1n||4n*W*D<=4n*D*D)throw Error("ratio");
hist[pal.size]=(hist[pal.size]||0)+1;count++;
}
return {limit,squarefree_cases:count,mixed_pairs:checked,palette_histogram:hist};
}
console.log(JSON.stringify(replaySharp(),null,2));
