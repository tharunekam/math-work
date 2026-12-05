function main(){
 const alphabets=[
 [[5,13,17,29],[37,41,53,61]],
 [[5,13,17,29],[101,109,113,137]],
 [[5,13,17,29],[1009,1013,1021,1033]]
 ];
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], norm=([x,y])=>x*x+y*y;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const cmp=(a,b)=>a<b?-1:a>b?1:0;
 const repr=p=>{for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("not split: "+p)};
 const out=[];
 for(const blocks of alphabets){
  const primes=blocks.flat(), pp=primes.map(BigInt), gens=primes.map(repr);
  let coef=[[],[]];for(let x=-16;x<=16;x++)for(let y=-16;y<=16;y++){let w=BigInt(x*x+y*y);if(w>0n&&pp.every(p=>w%p!==0n))coef[Number(w%2n)].push([BigInt(x),BigInt(y)])}
  const pointcmp=(a,b)=>cmp(norm(a.z),norm(b.z))||cmp(a.z[0],b.z[0])||cmp(a.z[1],b.z[1])||a.tag-b.tag;
  const clouds=[0,1].map(color=>{
   let list=[];
   for(let u=0;u<4;u++)for(let v=0;v<4;v++){
    const signs=pp.map((_,j)=>{let i=j%4,om=j<4?u:v;return i===om?0:i===3?((om+color)%2?1:-1):1});
    let g=[1n,0n];signs.forEach((s,j)=>{if(s)g=mul(g,[gens[j][0],BigInt(s)*gens[j][1]])});
    let tag=4*u+v;for(let c of coef[color])list.push({tag,signs,z:mul(g,c)});
   }
   return list.sort(pointcmp);
  });
  function select(color,n,policy){let arr=clouds[color], counts=Array(16).fill(0), seen=new Set(), chosen=[];
   function add(p){chosen.push(p);counts[p.tag]++;seen.add(p.z.join(","))}
   for(let p of arr){if(chosen.length===n)break;if(counts[p.tag]<(policy==="equal"?n/16:1))add(p)}
   if(policy==="shortest")for(let p of arr){if(chosen.length===n)break;if(!seen.has(p.z.join(",")))add(p)}
   if(chosen.length!==n||seen.size!==n)throw Error("bad selection");return {chosen,counts}
  }
  for(const n of [16,32,64,128])for(const policy of ["equal","shortest"]){
   const A=select(0,n,policy), B=select(1,n,policy), hist=new Map(), audit=new Map();
   let divisors=new Set(), g=0n, min=null,max=0n, maxNorm=0n, vectorHist=new Map();
   for(const a of A.chosen)for(const b of B.chosen){
    let x=a.z[0]-b.z[0], y=a.z[1]-b.z[1], t=x*x+y*y;
    if(t===0n)throw Error("overlap");
    let d=1n;for(let j=0;j<pp.length;j++)if(a.signs[j]!==0&&a.signs[j]===b.signs[j])d*=pp[j];
    for(let offset of [0,4])if(!a.signs.slice(offset,offset+4).some((s,j)=>s!==0&&s===b.signs[offset+j]))throw Error("no guaranteed block factor");
    if(t%d!==0n)throw Error("divisibility");
    divisors.add(d.toString());hist.set(t,(hist.get(t)||0)+1);g=gcd(g,t);if(min===null||t<min)min=t;if(t>max)max=t;
    const key=x+","+y;vectorHist.set(key,(vectorHist.get(key)||0)+1);
   }
   // Separately expressed dot-product calculation, with the other color as outer loop.
   for(const b of B.chosen)for(const a of A.chosen){
    const t=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);
    audit.set(t,(audit.get(t)||0)+1);
   }
   if(hist.size!==audit.size||[...hist].some(([s,c])=>audit.get(s)!==c))throw Error("hist disagreement");
   for(let p of [...A.chosen,...B.chosen])if(norm(p.z)>maxNorm)maxNorm=norm(p.z);
   out.push({blocks,n,policy,k:hist.size,pairs:n*n,gcd:g.toString(),min:min.toString(),max:max.toString(),physical_radius_squared:maxNorm.toString(),distinct_prescribed_divisors:divisors.size,distinct_vectors:vectorHist.size,max_vector_multiplicity:Math.max(...vectorHist.values()),quotas_A:A.counts,quotas_B:B.counts,audit:"identical full multiplicity map"});
  }
 }
 return out;
}
console.log(JSON.stringify(main(),null,2));
