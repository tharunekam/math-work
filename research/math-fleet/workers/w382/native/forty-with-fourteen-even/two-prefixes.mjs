/** Enumerate precisely the extensions of two opposite mandatory 14-site prefixes. */
export function twoPrefixes(seeds){
  const bit=Array.from({length:90},(_,i)=>1n<<BigInt(i));
  const reverse=w=>bit.reduce((s,b,i)=>w&b?s|bit[89-i]:s,0n);
  const valid=w=>{for(let d=1n;3n*d<90n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true;};
  const lines=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)lines.push([a,a+d,a+2*d,a+3*d]);
  const rows=[];
  for(const [i,l] of seeds.entries())for(const [j,r] of seeds.entries()){
    const seed=BigInt(l)|reverse(BigInt(r));
    const holes=lines.map(line=>line.filter(x=>!(bit[x]&seed)));
    if(holes.some(h=>!h.length))throw Error('inconsistent seed');
    const blocked=new Set(holes.filter(h=>h.length===1).map(h=>h[0]));
    const free=bit.map((v,i)=>i).filter(x=>!(seed&bit[x])&&!blocked.has(x));
    const idx=new Map(free.map((v,i)=>[v,i]));
    if(free.length>30)throw Error('32-bit continuation width');
    const ending=free.map(()=>[]);
    for(const h of holes)if(h.every(x=>idx.has(x))){
      const k=h.map(x=>idx.get(x));
      ending[Math.max(...k)].push(k.reduce((w,b)=>w|(1<<b),0));
    }
    const answers=[];let nodes=0;
    function scan(t,taken,k){
      nodes++;
      if(k+free.length-t<10)return;
      if(t===free.length){
        let physical=seed;for(let q=0;q<t;q++)if((taken>>>q)&1)physical|=bit[free[q]];
        answers.push({size:28+k,word:physical.toString()});return;
      }
      scan(t+1,taken,k);
      const withT=taken|(1<<t);
      if(ending[t].every(h=>(h&withT)!==h))scan(t+1,withT,k+1);
    }
    scan(0,0,0);
    answers.sort((a,b)=>BigInt(a.word)<BigInt(b.word)?-1:1);
    function halfCapacity(lo){
      const allowed=free.filter(k=>lo<=k&&k<lo+45);
      let max=0;
      function visit(w,k,n){
        if(n+allowed.length-k<=max)return;
        if(k===allowed.length){max=n;return;}
        if(valid(w|bit[allowed[k]]))visit(w|bit[allowed[k]],k+1,n+1);
        visit(w,k+1,n);
      }
      visit(seed,0,0);
      return max;
    }
    rows.push({i,j,available:free.length,nodes,half_capacities:[halfCapacity(0),halfCapacity(45)],answers});
  }
  return rows;
}