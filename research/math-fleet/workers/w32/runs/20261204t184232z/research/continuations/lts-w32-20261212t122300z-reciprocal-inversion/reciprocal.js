// Research only. Node.js independent exact rational enumeration.
const seeds=[[2,1],[3,2],[4,1],[5,2],[6,1],[5,4],[7,2],[6,5]];
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], cj=([x,y])=>[x,-y], neg=([x,y])=>[-x,-y], add=([x,y],[u,v])=>[x+u,y+v], norm=([x,y])=>x*x+y*y, key=a=>a.join(',');
const units=[[1,0],[-1,0],[0,1],[0,-1]];
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
const lcm=(a,b)=>a/gcd(a,b)*b;
let max=1;for(const f of seeds)max*=norm(f);
const limit=Math.ceil(Math.sqrt(6*max)), sieve=new Uint8Array(limit+1), primes=[];
for(let i=2;i<=limit;i++)if(!sieve[i]){primes.push(i);if(i*i<=limit)for(let j=i*i;j<=limit;j+=i)sieve[j]=1}
function valid(b){let q=norm(b);if(!Number.isSafeInteger(q)||q<=1||q%2===0||gcd(BigInt(b[0]),BigInt(b[1]))!==1n)return false;for(const p of primes){if(p*p>q)break;if(q%p===0){q/=p;if(p%4!==1||q%p===0)return false}}return q===1||q%4===1}
function build(k){const fs=seeds.slice(0,k),a=fs.reduce(mul,[1,0]),P=norm(a),seen=new Set([key(a),key(neg(a))]),bs=[];
for(let mask=0;mask<2**k;mask++){let z=[1,1];for(let i=0;i<k;i++)z=mul(z,mask&(1<<(k-1-i))?cj(fs[i]):fs[i]);for(const u of units){const b=add(a,mul(z,u));if(norm(add(b,neg(a)))!==2*P)throw Error('shell');if(!seen.has(key(b))&&valid(b)){if(norm(add(a,b))!==2*norm(b))throw Error('identity');bs.push(b);seen.add(key(b));seen.add(key(neg(b)))} }}return [a,bs]}
function orbit(b){return [...new Map([b,cj(b)].flatMap(z=>units.map(u=>mul(z,u))).map(z=>[key(z),z])).values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1])}
function control(bs,seed){const seen=new Set();return bs.map((b,i)=>{const opts=orbit(b).filter(z=>!seen.has(key(z))&&!seen.has(key(neg(z))));const z=opts[((i+1)*(i+seed+3)*17+seed*31)%opts.length];seen.add(key(z));seen.add(key(neg(z)));if(norm(z)!==norm(b))throw Error('radius');return z})}
function metrics(bs){const ns=bs.map(b=>BigInt(norm(b))),M=ns.reduce(lcm,1n),counts=new Map(),pin=new Map(),n=bs.length;const distinct=new Set(bs.map(key));if(distinct.size!==n||bs.some(b=>distinct.has(key(neg(b)))))throw Error('disjoint');
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let num=BigInt(norm(add(bs[i],bs[j]))),den=ns[i]*ns[j],g=gcd(num,den);if(!num)throw Error('zero');num/=g;den/=g;const label=num+'/'+den;counts.set(label,(counts.get(label)||0)+1);if(i===0)pin.set(label,(pin.get(label)||0)+1)}
let spectrumGcd=0n;for(const s of counts.keys()){const [u,v]=s.split('/').map(BigInt);if(M*M%v!==0n)throw Error('integrality');spectrumGcd=gcd(spectrumGcd,u*(M*M/v))}
return {n,K:counts.size,edges:n*n,first_pin_K:pin.size,first_pin_max:Math.max(...pin.values()),max_mixed_multiplicity:Math.max(...counts.values()),distinct_norms:new Set(ns).size,M:String(M),max_raw_radius_sq:String(M*M/ns.reduce((a,b)=>a<b?a:b)),gcd:String(spectrumGcd)}}
function run(){let rows=[];for(let k=2;k<=8;k++){const [a,bs]=build(k);for(const cap of [...new Set([24,64,160].map(x=>Math.min(x,bs.length)))].sort((a,b)=>a-b)){if(cap<2)continue;let w=[a,...bs.slice(0,cap)];rows.push({k,denominators:w,result:metrics(w),controls:[0,1,2].map(s=>metrics(control(w,s)))})}}return rows}
console.log(JSON.stringify(run(),null,2));
