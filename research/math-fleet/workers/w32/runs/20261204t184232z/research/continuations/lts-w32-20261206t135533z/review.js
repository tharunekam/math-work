function review(cases){
 const rows=[];let pairs=0,groups=0,entries=0;
 for(const c of cases){
  const n=c.n, ids=c.A.concat(c.B).map(p=>p.join(":"));
  if(c.A.length!==n||c.B.length!==n||new Set(ids).size!==2*n)throw Error("disjointness");
  const primes=c.blocks.flat(), p=BigInt(c.blocks[0][c.share]),q=BigInt(c.blocks[1][c.share]); 
  const hist=new Map(), support=new Map(), core=new Set(), noncore=new Set();let gcd=0n, noCommon=0, bothAbsent=0,firstAbsent=0,secondAbsent=0, maxNorm=0n;
  for(const [x,y] of c.A)for(const [u,v] of c.B){
   const dx=BigInt(x)-BigInt(u),dy=BigInt(y)-BigInt(v),d=dx*dx+dy*dy;
   if(d<=0n)throw Error("zero norm");
   const m=primes.reduce((z,r,i)=>z+Number(d%BigInt(r)===0n)*(1<<i),0);
   if(!(m&7)||!(m&56))throw Error("missing block");
   support.set(m,(support.get(m)||0)+1);
   const fa=d%p!==0n,fb=d%q!==0n;
   if(fa||fb){noCommon++;noncore.add(d)}else core.add(d);
   if(fa&&fb)bothAbsent++;if(fa)firstAbsent++;if(fb)secondAbsent++;
   hist.set(d,(hist.get(d)||0)+1);
   let a=gcd,bb=d;while(bb!==0n){let z=a%bb;a=bb;bb=z}gcd=a;
   if(d>maxNorm)maxNorm=d;
  }
  if(hist.size!==c.palette||gcd!==BigInt(c.gcd)||maxNorm!==BigInt(c.maxNorm)||core.size+noncore.size!==hist.size)throw Error("palette mismatch");
  pairs+=n*n;entries+=hist.size;groups+=support.size;
  rows.push({blocks:c.blocks,share:c.share,trial:c.trial,n,off:c.off,palette:hist.size,commonProductPalette:core.size,nonCommonProductPalette:noncore.size,noCommon,bothAbsent,firstAbsent,secondAbsent,divisorSupport:[...support].sort((a,b)=>a[0]-b[0])});
 }
 return {pairs,entries,groups,rows};
}
const fs=require('fs');console.log(JSON.stringify(review(JSON.parse(fs.readFileSync(process.argv[2]||'coordinates.json','utf8')))));
