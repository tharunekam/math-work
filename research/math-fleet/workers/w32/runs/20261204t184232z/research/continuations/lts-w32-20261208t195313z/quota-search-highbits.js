// Exact BigInt balanced quota search. Research only.
function main(){
const P=[[5,13,17,29],[101,109,113,137]], ps=P.flat(), q=ps.reduce((a,b)=>a*BigInt(b),1n);
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], N=([a,b])=>a*a+b*b, abs=x=>x<0n?-x:x;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a};
const split=p=>{for(let x=1;x*x<p;x++)for(let y=x;y*y+x*x<=p;y++)if(x*x+y*y===p)return [BigInt(x),BigInt(y)];throw Error('split')};
const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]], pool=[[],[]];
const key=z=>z.x+','+z.y;
for(const f of P[0])for(const g of P[1]){
 const Z=f*g, types=[f,g], candidates=new Map();
 for(const flip1 of [0,...P[0].filter(x=>x!==f)])for(const flip2 of [0,...P[1].filter(x=>x!==g)]){
  let z=[1n,0n];for(const p of ps){let a;if(types.includes(p))a=[BigInt(p),0n];else{a=split(p);if(p===flip1||p===flip2)a=[a[0],-a[1]]}z=mul(z,a)}
  for(const v of [[1n,0n],[1n,1n]])for(const u of units){
   const [x,y]=mul(mul(z,v),u), norm=x*x+y*y, U=Number(norm/q);
   if(norm%q||gcd(gcd(x,y),q)!==BigInt(Z)||U%Z||U/Z>2)throw Error('coordinate');
   const obj={x,y,Z,U};candidates.set(key(obj),obj);
  }
 }
 for(let c=0;c<2;c++){
  const a=[...candidates.values()].filter(z=>c===0?(z.y>0n||z.y===0n&&z.x>0n):(z.y<0n||z.y===0n&&z.x<0n));
  a.sort((a,b)=>abs(a.y)<abs(b.y)?-1:abs(a.y)>abs(b.y)?1:a.x>b.x?-1:a.x<b.x?1:0);
  pool[c].push(a);
 }
}
const D=(a,b)=>(a.x-b.x)**2n+(a.y-b.y)**2n;
const D2=(a,b)=>a.x*a.x+a.y*a.y+b.x*b.x+b.y*b.y-2n*(a.x*b.x+a.y*b.y);
let seed=195313>>>0;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
let result=[];
for(const n of [128,256,512]){
 const quota=n/16, S=pool.map(c=>c.flatMap(t=>t.slice(0,quota)));
 if(S.some(a=>a.length!==n))throw Error('quota');
 const chosen=S.map(a=>new Set(a.map(key))), counts=new Map();
 function add(d,delta){let v=(counts.get(d)||0)+delta;if(v<0)throw Error('negative');if(v)counts.set(d,v);else counts.delete(d)}
 for(const a of S[0])for(const b of S[1])add(D(a,b),1);
 const initial=counts.size;let accepted=0, strict=0, attempted=0;
 // Alternate colors; each candidate swap preserves all 16 exact full-slot quotas.
 for(let i=0;i<16*n;i++){
  const c=i%2, j=rng(n), old=S[c][j], type=Math.floor(j/quota), cand=pool[c][type][rng(pool[c][type].length)];
  if(chosen[c].has(key(cand)))continue;attempted++;
  const before=counts.size;
  for(const b of S[1-c]){add(D(old,b),-1);add(D(cand,b),1)}
  if(counts.size<=before){accepted++;if(counts.size<before)strict++;chosen[c].delete(key(old));chosen[c].add(key(cand));S[c][j]=cand}
  else for(const b of S[1-c]){add(D(cand,b),-1);add(D(old,b),1)}
 }
 // Independent direct norm-dot replay with a fresh complete histogram.
 const replay=new Map();let spec=0n, coverage=0, edge=0;
 for(const a of S[0])for(const b of S[1]){const d=D2(a,b);if(d!==D(a,b)||d<=0n)throw Error('distance');edge++;replay.set(d,(replay.get(d)||0)+1);spec=gcd(spec,d);for(const block of P){if(!block.some(p=>d%BigInt(p)===0n))throw Error('coverage');coverage++}}
 if(replay.size!==counts.size||[...replay].some(([k,v])=>counts.get(k)!==v))throw Error('replay');
 let ordered=0,sameRadius=0,radialTransfer=0,maxFiber=0,minPin=n, maxRadGcd=0n,tail=[0,0,0,0],cut=[5,50,500,1000];
 for(let c=0;c<2;c++)for(const a of S[c]){
  const rows=new Map();for(const b of S[1-c]){let d=D2(a,b);if(!rows.has(d))rows.set(d,[]);rows.get(d).push(b)}
  minPin=Math.min(minPin,rows.size);
  for(const bs of rows.values()){maxFiber=Math.max(maxFiber,bs.length);for(const b of bs)for(const d of bs){if(b===d)continue;ordered++;
   if(b.U===d.U)sameRadius++;
   const gu=gcd(BigInt(b.U),BigInt(d.U)),gz=gcd(BigInt(b.Z),BigInt(d.Z)),v=BigInt(b.U/b.Z)*BigInt(d.U/d.Z);
   if(gz*v%gu)throw Error('transfer');radialTransfer++;if(gu>maxRadGcd)maxRadGcd=gu;
   for(let j=0;j<cut.length;j++)if(gu>=BigInt(cut[j]))tail[j]++;
  }}
 }
 const out={n,initial,K:replay.size,accepted,strict,attempted,edge,coverage,spectrum_gcd:String(spec),ordered,sameRadius,radialTransfer,maxFiber,minPin,maxRadGcd:String(maxRadGcd),cut,tail,types:S.map(a=>new Set(a.map(z=>z.Z)).size),radialTypes:S.map(a=>new Set(a.map(z=>z.U)).size),minZ:Math.min(...S.flat().map(z=>z.Z)),maxU:Math.max(...S.flat().map(z=>z.U))};
 result.push({stats:out,points:S.map(a=>a.map(z=>[String(z.x),String(z.y),z.Z,z.U]))});
}
return {primes:P,q:String(q),pool:pool.map(a=>a.map(t=>t.length)),results:result};
}

if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(main(),null,2));
