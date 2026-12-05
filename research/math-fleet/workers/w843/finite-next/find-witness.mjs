async function lowerWitness(cutoff,length){
 const primes=[];for(let p=2;p<=cutoff;p++)if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(q=>p%q))primes.push(p);
 const modulus=primes.slice(3);
 const pop=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24};
 const nbits=n=>n>=32?0xffffffff:(2**Math.max(n,0)-1);
 let total=0;
 for(const a of [1,0])for(let b=0;b<3;b++)for(let c=0;c<5;c++){
  const rows=modulus.map(p=>({lo:new Uint32Array(p),hi:new Uint32Array(p)})),sites=[];
  for(let n=1;n<=length;n++)if(n%2!==a&&n%3!==b&&n%5!==c){const j=sites.length;for(let i=0;i<modulus.length;i++)(j<32?rows[i].lo:rows[i].hi)[n%modulus[i]]|=1<<(j%32);sites.push(n);}
  if(sites.length>64)throw Error('too many residual sites');
  const chosen=Array(modulus.length).fill(0);let nodes=0;
  function dfs(lo,hi,active,free){
    nodes++;const needed=pop(lo)+pop(hi);if(!needed)return true;
    let capacity=pop(free),pick=-1,best=-1,least=Infinity;
    for(let i=0;i<modulus.length;i++)if(active&(1<<i)){
      let max=1,several=0;for(let r=0;r<modulus[i];r++){const k=pop(rows[i].lo[r]&lo)+pop(rows[i].hi[r]&hi);if(k>1){several++;max=Math.max(max,k);}}
      capacity+=max;
      if(!several){active^=1<<i;free|=1<<i;}else if(max>best||max===best&&several<least){pick=i;best=max;least=several;}
    }
    if(capacity<needed)return false;
    if(pick<0){
      const remaining=sites.filter((n,j)=>j<32?lo&(1<<j):hi&(1<<(j-32)));
      const vars=modulus.map((_,i)=>i).filter(i=>free&(1<<i));
      if(remaining.length>vars.length)throw Error('bad singleton capacity');
      remaining.forEach((n,j)=>{chosen[vars[j]]=n%modulus[vars[j]]});
      return true;
    }
    const required=needed-capacity+best,rs=rows[pick],rest=active^(1<<pick),options=[];
    for(let r=0;r<modulus[pick];r++){const l=rs.lo[r]&lo,h=rs.hi[r]&hi,size=pop(l)+pop(h);if(size>=required)options.push({r,l,h,size});}
    options.sort((a,b)=>b.size-a.size||a.r-b.r);let empty=false;
    for(const opt of options){if(!opt.size){if(empty)continue;empty=true;}chosen[pick]=opt.r;if(dfs(lo^opt.l,hi^opt.h,rest,free))return true;}
    return false;
  }
  const success=dfs(nbits(sites.length),nbits(sites.length-32),(1<<modulus.length)-1,0);
  total+=nodes;console.error(JSON.stringify({profile:[a,b,c],nodes,total,success}));
  if(success){const residues=[a,b,c,...chosen];for(let n=1;n<=length;n++)if(!primes.some((p,i)=>n%p===residues[i]))throw Error('claimed covering false');return {cutoff,length,primes,residues,total,nodes};}
  await new Promise(resolve => setImmediate(resolve));
 }
 throw Error('all exact residue profiles infeasible');
}

lowerWitness(Number(process.argv[2]),Number(process.argv[3])).then(r=>process.stdout.write(JSON.stringify(r,null,2)+"\n"));
