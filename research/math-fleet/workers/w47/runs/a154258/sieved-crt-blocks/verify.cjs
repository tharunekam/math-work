function main(){
function ok(x){if(!x)throw Error("assertion failed")}
function mod(a,p){const r=a%p;return r<0n?r+p:r}
function primes(n){const s=new Uint8Array(n+1),ps=[];for(let i=2;i<=n;i++)if(!s[i]){ps.push(i);if(i*i<=n)for(let j=i*i;j<=n;j+=i)s[j]=1;}return ps}
function inv(a,p){let r=p,s=a,u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}ok(r===1n);return mod(u,p)}
function solve(m,L,parity){
let f=[0n,1n];for(let i=2;i<=m+2;i++)f.push(f[i-1]+f[i-2]);
const B=f[m],offsets=new Set();
for(let i=2;i<=m;i++)for(let t=2;f[t]*f[t]<=B;t++){const d=f[i]+f[t]*f[t];if(d<=B&&(f[i]%2n||f[t]%2n))for(let j=0;j<L;j++){const b=d-BigInt(j);if(mod(b,2n)!==BigInt(parity))offsets.add(b);}}
let rem=[...offsets].sort((a,b)=>a<b?-1:a>b?1:0),K=rem.length;
const x=Math.floor(K/Math.ceil(Math.log2(Math.max(K,2)))**2),ps=primes(Math.max(100,10*K)),choices=[[2,parity]];
let boundNum=BigInt(K),boundDen=1n;
for(const p of ps){if(p===2)continue;if(p>x)break;const pp=BigInt(p),counts=new Int32Array(p);for(const b of rem)counts[Number(mod(b,pp))]++;
let best=0;for(let r=1;r<p;r++)if(counts[r]>counts[best])best=r;
rem=rem.filter(b=>mod(b,pp)!==BigInt(best));choices.push([p,best]);boundNum*=BigInt(p-1);boundDen*=pp;ok(BigInt(rem.length)*boundDen<=boundNum);}
const survivors=rem.length,small=choices.length-1;let idx=0;
for(const p of ps){if(idx===rem.length)break;if(p<=Math.max(2,x))continue;choices.push([p,Number(mod(rem[idx++],BigInt(p)))]);}
ok(idx===rem.length);let a=0n,M=1n;
for(const [p,r] of choices){const pp=BigInt(p);a+=M*mod((BigInt(r)-a)*inv(M%pp,pp),pp);M*=pp;ok(a>=0n&&a<M);}
const maxP=BigInt(choices.at(-1)[0]),n=a+M*(1n+(B+maxP)/M);
ok(n>B+maxP);ok(n%2n===BigInt(parity));
for(const [p,r] of choices)ok(n%BigInt(p)===BigInt(r));
let direct=0,even=0,odd=0;
// Independently enumerate the original pairs in reversed coordinate order and check actual residuals.
for(let j=0;j<L;j++)for(let t=2;f[t]*f[t]<=B;t++)for(let i=2;f[i]<=B;i++){
const d=f[i]+f[t]*f[t];if(d>B||!(f[i]%2n||f[t]%2n))continue;
const residual=n+BigInt(j)-d;ok(residual>maxP);direct++;
if(residual%2n===0n){even++;continue;}odd++;
ok(choices.slice(1).some(([p])=>residual%BigInt(p)===0n));
}
return {m,L,parity,B:B.toString(),distinctOddResidualOffsets:K,smallPrimeCutoff:x,smallPrimes:small,survivors,oddPrimes:choices.length-1,largestPrime:Number(maxP),modulusBits:M.toString(2).length,startBits:n.toString(2).length,originalPairsChecked:direct,evenResiduals:even,oddResiduals:odd,greedyBoundVerified:true,allResidualsHaveProperPrimeDivisor:true,...(m===24?{start:n.toString(),modulus:M.toString(),choices}: {})};
}
const cases=[];for(const m of [24,48,72,96])for(const L of [1,4,8])for(const parity of [0,1])cases.push(solve(m,L,parity));
return {cases,totalOriginalPairs:cases.reduce((s,c)=>s+c.originalPairsChecked,0),totalOddResiduals:cases.reduce((s,c)=>s+c.oddResiduals,0),scope:"Exact integer construction; no Lean acceptance or unrestricted existence claim."};
}
console.log(JSON.stringify(main(),null,2));
