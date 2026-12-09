function denseSunAudit() {
  const X = 100000, primeUpper = 150000;
  const S = [2,3,4,5,6,7,8], T = [9,10,11,12];
  const F = [0,1]; for (let i=2;i<=12;i++) F.push(F[i-1]+F[i-2]);
  const composite = new Uint8Array(primeUpper+1);
  for (let p=2;p*p<=primeUpper;p++) if(!composite[p]) {
    for(let j=p*p;j<=primeUpper;j+=p) composite[j]=1;
  }
  const primes=[]; for(let p=X;p<=primeUpper;p++) if(!composite[p]) primes.push(p);
  const offsets=new Set(), allowed=[];
  for(let i=0;i<S.length;i++) for(let j=0;j<T.length;j++){
    if((F[S[i]]%2)+(F[T[j]]%2)===0)continue;
    const shift=F[S[i]]+F[T[j]]**2;
    if(offsets.has(shift))throw Error("coincident shift");
    offsets.add(shift); allowed.push({i,j,shift,bit:1<<(T.length*i+j)});
  }
  const maxN=primeUpper+Math.max(...offsets), graphs=new Uint32Array(maxN+1);
  for(const {shift,bit} of allowed)for(const p of primes)graphs[p+shift]|=bit;
  const population=x=>{let t=x>>>0,c=0;while(t){t=(t&(t-1))>>>0;c++;}return c;};
  const verts=[];for(let i=0;i<S.length+T.length;i++){
    let covering=0;
    for(const a of allowed)if(i===a.i||i===S.length+a.j)covering|=a.bit;
    verts.push(covering);
  }
  const covers=[[],[],[],[]];
  for(let mask=0;mask<(1<<verts.length);mask++){
    const size=population(mask);if(size>3)continue;
    let covered=0;for(let h=0;h<verts.length;h++)if((mask>>h)&1)covered|=verts[h];
    covers[size].push(covered);
  }
  const kinds=new Map(), allTypes=new Set(graphs);
  function matching(mask) {
    let states=1; // bit q represents an attainable set q of used squared indices.
    for(let i=0;i<S.length;i++){
      const before=states,available=(mask>>>(4*i))&15;
      for(let q=0;q<16;q++)if((before>>>q)&1){
        for(let j=0;j<4;j++)if((available&(1<<j))&&!(q&(1<<j)))states|=1<<(q|(1<<j));
      }
    }
    let best=0;
    for(let q=0;q<16;q++)if((states>>>q)&1)best=Math.max(best,population(q));
    return best;
  }
  let exhaustiveSubmasks=0;
  const subMatch=new Map([[0,0]]);
  const match=x=>{if(!subMatch.has(x))subMatch.set(x,matching(x));return subMatch.get(x);};
  for(const g of allTypes) {
    const cap=[0,0,0,0,0], exhaustive=[0,0,0,0,0], degree=population(g);
    for(let k=2;k<=4;k++)for(let v=0;v<k;v++)for(const c of covers[v])cap[k]=Math.max(cap[k],population(g&c));
    for(let h=g;;h=(h-1)&g) {
      exhaustiveSubmasks++;
      const matchingSize=match(h), d=population(h);
      for(let k=2;k<=4;k++)if(matchingSize<k)exhaustive[k]=Math.max(exhaustive[k],d);
      if(!h)break;
    }
    if(cap.join()!==exhaustive.join())throw Error("cover/submask mismatch");
    kinds.set(g,{cap,degree,nu:match(g)});
  }
  function summary(parity) {
    let retained=0,active=0;const items={2:[],3:[],4:[]};const baselines={2:0,3:0,4:0},hist=[0,0,0,0,0];
    for(let n=X;n<=maxN;n++){
      if(parity!==null&&n%2!==parity)continue;
      const w=kinds.get(graphs[n]);if(!w.degree)continue;
      retained+=w.degree;active++;hist[w.nu]++;
      for(let k=2;k<=4;k++){baselines[k]+=w.cap[k];if(w.degree>w.cap[k])items[k].push(w.degree-w.cap[k]);}
    }
    const count={};
    for(let k=2;k<=4;k++){
      const all=items[k].sort((x,y)=>y-x);
      const losses={};for(const j of [0,99,999,4999])if(j<all.length)losses[j+1]=baselines[k]+all.slice(0,j).reduce((a,b)=>a+b,0)+1;
      if(baselines[k]+all.reduce((x,y)=>x+y,0)!==retained)throw Error("lost incidence");
      count[k]={fullyAvailableOutputs:all.length,maxRetainedWithNoGoodOutput:baselines[k],minRetainedForAtLeast:losses};
    }
    return {retained,active,fullMatchingSizeHistogram:hist,frontier:count};
  }
  const full=summary(null),even=summary(0),odd=summary(1);
  if(full.retained!==allowed.length*primes.length||even.retained+odd.retained!==full.retained)throw Error("first moment mismatch");
  return {prime_interval:[X,primeUpper],S,T,odd_primes:primes.length,admissible_index_pairs:allowed.length,
    output_interval:[X,maxN],distinct_observed_graphs:kinds.size,enumerated_submasks_with_multiplicity:exhaustiveSubmasks,
    distinct_submasks_checked:subMatch.size,distinct_primes_for_each_output:true,full,even,odd};
}

console.log(JSON.stringify(denseSunAudit(), null, 2));
