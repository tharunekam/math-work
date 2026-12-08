// Exact BigInt research-only experiment
console.log(JSON.stringify((function experiment(){
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],N=([x,y])=>x*x+y*y;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const mod=(a,p)=>(a%p+p)%p;
function inv(a,p){for(let i=1n;i<p;i++)if(mod(a*i,p)===1n)return i;throw Error("inverse")}
function factor(p){for(let x=1;x*x<p;x+=2){const y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")}
const cases=[
{blocks:[[5,13,17]],L:2},
{blocks:[[17,29,37],[101,109,113]],L:8},
{blocks:[[29,37,41],[101,109,113],[1009,1013,1021]],L:10},
{blocks:[[17,29,37,41],[1009,1013,1021,1033]],L:8}
];
const results=[];
for(const c of cases){
 const primes=c.blocks.flat().map(BigInt),q=primes.reduce((a,b)=>a*b,1n),k=c.blocks.length;
 assert(primes.every(p=>p>BigInt(2*c.L)),"scale residues");
 let words=[{supp:[],z:[1n,0n]}];
 for(let j=0;j<k;j++){
  let opts=[];
  for(let p0 of c.blocks[j])for(let orientation of [0,1]){
   let p=BigInt(p0),f=factor(p0);if(orientation)f=[f[0],-f[1]];
   const m=c.blocks[j].reduce((a,v)=>a*BigInt(v),1n)/p;
   opts.push({z:[m*f[0],m*f[1]],p,orientation});
  }
  words=words.flatMap(w=>opts.map(o=>({supp:[...w.supp,{p:o.p,orientation:o.orientation}],z:mul(w.z,o.z)})));
 }
 const A=words,B=words.map(w=>({...w,z:[-w.z[1],w.z[0]]})),n=A.length;
 const uniq=z=>z.join(",");
 assert(new Set(A.map(a=>uniq(a.z))).size===n&&new Set(B.map(b=>uniq(b.z))).size===n,"size");
 const has=(w,p)=>w.supp.some(o=>o.p===p);
 // Precompute normalized residues modulo the selected Gaussian prime.
 const slots=[];
 for(const p of primes)for(let orientation of [0,1]){
   let [x,y]=factor(Number(p));if(orientation)y=-y;
   let r=mod(-x*inv(y,p),p);
   const residue=w=>{
    const [a,b]=w.z;
    assert((a*x+b*y)%p===0n&&(b*x-a*y)%p===0n,"Gaussian quotient");
    const v=mod((a*x+b*y)/p+r*((b*x-a*y)/p),p);
    assert(v!==0n,"exact exponent one");return v;
   };
   const am=A.map(a=>has(a,p)?null:residue(a));
   const bm=B.map(b=>b.supp.some(o=>o.p===p&&o.orientation===orientation)?residue(b):null);
   const ac=new Map(),bc=new Map();
   for(const v of am)if(v!==null)ac.set(v,(ac.get(v)||0)+1);
   for(const v of bm)if(v!==null)bc.set(v,(bc.get(v)||0)+1);
   slots.push({p,orientation,am,bm,ac,bc});
 }
 const byPrime=new Map(primes.map(p=>[p,slots.filter(s=>s.p===p)]));
 let perScale=[],badByPair=Array(n*n).fill(0),erasuresByPair=Array(n*n).fill(0),nChecked=0,nCovered=0;
 for(let ii=0;ii<c.L;ii++){
  const u=BigInt(2*ii+1),palette=new Set(),scaled=A.map(a=>[u*a.z[0],u*a.z[1]]);
  assert(new Set([...scaled,...B.map(w=>w.z)].map(uniq)).size===2*n,"disjoint");
  let G=0n,badEdges=0,erasures=0,minGood=n,maxGood=0,minPin=n;
  let cancellationCover=0;
  for(const slot of slots)for(const [r,cnt] of slot.ac)cancellationCover+=cnt*(slot.bc.get(mod(u*r,slot.p))||0);
  for(let ai=0;ai<n;ai++){
   const a=A[ai],az=scaled[ai],labels=new Set(),goodLabels=new Map();let good=0;
   for(let bi=0;bi<n;bi++){
    const b=B[bi],d=N([az[0]-b.z[0],az[1]-b.z[1]]);
    assert(d>0n,"positive");G=gcd(G,d);palette.add(d);labels.add(d);
    assert(d===N(az)+N(b.z)-2n*(az[0]*b.z[0]+az[1]*b.z[1]),"dot identity");
    let count=0;
    for(const o of b.supp){
     if(has(a,o.p))continue;
     const slot=byPrime.get(o.p)[o.orientation],bad=d%(o.p*o.p)===0n;
     const predicted=mod(u*slot.am[ai],o.p)===slot.bm[bi];
     assert(bad===predicted,"residue cancellation equivalence");
     nChecked++;
     if(bad)count++;
    }
    for(const p of primes)if(!has(a,p)&&!has(b,p)){assert(d%(p*p)===0n,"both full");nCovered++}
    if(count){badEdges++;badByPair[ai*n+bi]++;erasures+=count;erasuresByPair[ai*n+bi]+=count}
    else{
     good++;
     const support=b.supp.map(o=>String(o.p)).join(","),g=goodLabels.get(d);
     if(g){assert(g.support===support&&g.count===1,"decoded circle fiber");g.count++}else goodLabels.set(d,{support,count:1})
    }
   }
   assert(labels.size>=Math.ceil(good/2),"actual pin bound");
   minPin=Math.min(minPin,labels.size);minGood=Math.min(minGood,good);maxGood=Math.max(maxGood,good);
  }
  assert(erasures===cancellationCover,"exact cover count");
  assert(badEdges>=n*Math.max(0,n-2*palette.size),"necessary cover");
  assert(primes.every(p=>G%p!==0n),"primitive at allocated primes");
  perScale.push({u:Number(u),K:palette.size,rawGcd:String(G),badEdges,erasures,minGood,maxGood,minPin});
 }
 assert(Math.max(...erasuresByPair)<=k,"at most one scale per omitted slot");
 assert(Math.max(...badByPair)<=k,"bad scale budget");
 let budget=perScale.reduce((s,v)=>s+v.badEdges,0);assert(budget<=k*n*n,"total bad budget");
 assert(perScale.some(v=>v.maxGood>=n*(1-k/c.L)),"averaging");
 // Exact radius/period upper bound for all scaled configurations.
 const H=A.reduce((a,w)=>N(w.z)>a?N(w.z):a,0n)*BigInt(2*c.L-1)**2n;
 let power=0;while(H*10n**BigInt(2*(power+1))<q*q)power++;
 results.push({blocks:c.blocks,L:c.L,n,pairs:n*n*c.L,cancellationTests:nChecked,bothFullTests:nCovered,badEdgeBudget:budget,erasureBudget:perScale.reduce((s,v)=>s+v.erasures,0),maxBadScales:Math.max(...badByPair),maxErasuresAcrossScales:Math.max(...erasuresByPair),heightOverSquarefreePeriodStrictPower:power,perScale});
}
return results;
})(),null,2));
