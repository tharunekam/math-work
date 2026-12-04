// Reproduce with: node pair-orbit-cover.js 373
function replay(bound=373){
  const gcd=(a,b)=>b?gcd(b,a%b):a, lcm=(a,b)=>a/gcd(a,b)*b;
  const primes=n=>Array.from({length:Math.floor((n-1)/2)},(_,i)=>2*i+3).filter(p=>{for(let d=3;d*d<=p;d+=2)if(p%d===0)return false;return true});
  const ps=primes(bound), cycles=new Map(), cache=new Map();
  for(const p of ps){let a=0,b=1,v=[];do{v.push(a);[a,b]=[b,(a+b)%p]}while(a!==0||b!==1);if(v.length%2)throw Error("odd period");cycles.set(p,v)}
  const peak=(p,g)=>{const key=p+":"+g;if(cache.has(key))return cache.get(key);const v=cycles.get(p),T=v.length,d=T/g;if(T%g||g%2)throw Error("bad orbit");if(d<=2)return d*d;let m=0;const bins=new Uint32Array(p);for(let x=0;x<g;x++)for(let y=0;y<g;y++){bins.fill(0);for(let i=x;i<T;i+=g)for(let j=y;j<T;j+=g){let r=(v[i]+v[j]*v[j])%p;let n=++bins[r];if(n>m)m=n}}if(m>2*d)throw Error("Cassini bound violated");cache.set(key,m);return m};
  let rem=ps,steps=[];
  while(true){let powers=new Set();for(let p of rem){let T=cycles.get(p).length;for(let q of [2,...primes(T)])for(let h=q;T%h===0;h*=q)powers.add(h)}let best=null;for(let h of [...powers].sort((a,b)=>a-b)){let cut=rem.filter(p=>cycles.get(p).length%h===0),keep=rem.filter(p=>cycles.get(p).length%h!==0);if(!cut.length)continue;let L=keep.reduce((x,p)=>lcm(x,BigInt(cycles.get(p).length)),6n);let num=0n,den=1n;let bounds=cut.map(p=>{let T=cycles.get(p).length,g=Number(gcd(L,BigInt(T))),d=T/g,m=peak(p,g);num=num*BigInt(d*d)+BigInt(m)*den;den*=BigInt(d*d);let f=gcd(num,den);num/=f;den/=f;return {p,T,g,d,peak_bound:m}});if(num<den&&(!best||cut.at(-1)>best.cut.at(-1)))best={cut,keep,stride:String(L),cost:String(num)+(den===1n?"":"/"+den),bounds}}if(!best)break;steps.push({stride:best.stride,cost:best.cost,bounds:best.bounds});rem=best.keep}
  const core=rem, f=[0n,1n];for(let i=0;i<48;i++)f.push(f.at(-1)+f.at(-2));
  const pop=x=>{let n=0;for(const c of x.toString(16))n+=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(c,16)];return n};
  const certificates=[0,1].map(parity=>{let pairs=[];for(let s=2;s<=49;s++)for(let t=2;t<=49;t++)if((f[s]%2n||f[t]%2n)&&(f[s]+f[t]**2n)%2n!==BigInt(parity))pairs.push(f[s]+f[t]**2n);let masks=new Map();for(let p of core){let a=Array(p).fill(0n);pairs.forEach((v,i)=>a[Number(v%BigInt(p))]|=1n<<BigInt(i));masks.set(p,a.filter(x=>x!==0n))}
    let nodes=0;function search(active,pr){nodes++;if(!active)return true;let size=pop(active),peaks=pr.map(p=>Math.max(...masks.get(p).map(x=>pop(x&active)))),upper=peaks.reduce((a,b)=>a+b,0);if(upper<size)return false;let qi=peaks.indexOf(Math.max(...peaks)),q=pr[qi],cap=upper-peaks[qi],rest=pr.filter(p=>p!==q);for(let x of masks.get(q)){let left=active&~x;if(pop(left)<=cap&&search(left,rest))return true}return false}
    let covering_exists=search((1n<<BigInt(pairs.length))-1n,core);if(covering_exists)throw Error("cover found");return {parity,index_range:[2,49],pairs:pairs.length,nodes,covering_exists}});
  return {bound,odd_prime_count:ps.length,core,peeling:steps,certificates};
}
console.log(JSON.stringify(replay(Number(process.argv[2] || 373)), null, 2));
