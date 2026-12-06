function primes(b){const a=new Uint8Array(b+1),p=[];for(let i=2;i<=b;i++){if(a[i])continue;p.push(i);for(let j=i*i;j<=b;j+=i)a[j]=1}return p}
function double(p,d){let a=1n,s=BigInt(p);for(let j=0;j<d;j++){a|=a<<s;s*=2n}return a}
function quotient(p,d){return((1n<<(BigInt(p)<<BigInt(d)))-1n)/((1n<<BigInt(p))-1n)}
function clipped(p,L){return((1n<<BigInt(p*Math.ceil(L/p)))-1n)/((1n<<BigInt(p))-1n)}
function bench(S,max,reps){const ps=primes(max).filter(k=>k>2),dt=[0,0,0];let verified=0;for(let z=0;z<reps;z++){const out=[];for(let mode=0;mode<3;mode++){let a=[],start=Date.now();for(const p of ps){const L=S+p,d=Math.floor(Math.log2(Math.floor(L/p)))+1,m=(1n<<BigInt(L))-1n;const u=mode===0?double(p,d):mode===1?quotient(p,d):clipped(p,L);a.push(u&m)}dt[mode]+=Date.now()-start;out.push(a)}for(let i=0;i<ps.length;i++){if(out[0][i]!==out[1][i]||out[0][i]!==out[2][i])throw Error("Mismatch");verified++}}return {S,max,primes:ps.length,reps,verified,doubling_ms:dt[0],padded_quotient_ms:dt[1],clipped_quotient_ms:dt[2]}}
if (require.main === module) console.log(JSON.stringify([bench(65536,1824,8),bench(262144,2342,6)]));
