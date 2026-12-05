// Target intervals consist of genuine, fixed-eligibility Catalan/Fibonacci shifts.
// Invoking runProbe returns an exact result on the set selected by this finite beam.
function runProbe(primeOrders, width) {
  const start=3113727294629421, end=3416454622906710;
  const fib=[0n,1n], cat=[1n];
  while (fib.at(-1)<=BigInt(end)) fib.push(fib.at(-1)+fib.at(-2));
  for(let i=0;cat.at(-1)<=BigInt(end);i++) cat.push(cat.at(-1)*BigInt(4*i+2)/BigInt(i+2));
  const pairs=new Map();
  for(let s=2;s<fib.length;s++) for(let t=1;t<cat.length;t++) {
    const h=fib[s]+cat[t];
    if(h+3n>BigInt(end)) continue;
    if(h+3n>BigInt(start)) throw Error("eligibility varies inside interval");
    const d=Number(h); if(!pairs.has(d)) pairs.set(d,[]);
    pairs.get(d).push([s,t]);
  }
  const shifts=Array.from(pairs.keys()).sort((a,b)=>a-b);
  const mods=new Map();
  for(const p of new Set(primeOrders.flat())) mods.set(p,shifts.map(h=>h%p));
  const family=[], cands=new Set(), traces=[];
  for(const ord of primeOrders){
    let states=[{r:0,c:shifts.map((_,j)=>j)}],M=1;
    for(const p of ord){
      if(M*p>Number.MAX_SAFE_INTEGER) throw Error("wheel modulus does not fit exactly");
      const rs=mods.get(p), next=[];
      for(const st of states){
        let counts=new Uint16Array(p);
        for(const j of st.c)counts[rs[j]]++;
        for(let k=0;k<p;k++){
          const r=st.r+k*M, first=start+((r-start)%(M*p)+(M*p))%(M*p);
          if(first>end || (p===2&&r%2===0))continue;
          const phase=r%p;
          next.push({n:st.c.length-counts[phase],r,old:st,phase});
        }
      }
      next.sort((a,b)=>a.n-b.n||a.r-b.r);
      states=next.slice(0,width).map(q=>({r:q.r,c:q.old.c.filter(j=>rs[j]!==q.phase)}));
      M*=p;
      traces.push([ord.join("."),p,states.length,states[0].c.length,states.at(-1).c.length]);
    }
    const sh=states.map(q=>[q.r,q.c.length]);
    for(const [r] of sh){
      const kmin=Math.ceil((start-r)/M),kmax=Math.floor((end-r)/M);
      for(let k=kmin;k<=kmax;k++){
        const n=r+k*M; if(n<start||n>end||n%M!==r)throw Error("representative error");
        cands.add(n);
      }
    }
    family.push({order:ord,modulus:M,classes:sh});
  }
  return {start,end,shifts,pairs,family,traces,targets:[...cands].sort((a,b)=>a-b)};
}
function checkProbe(targets,shifts,pairs) {
  const bases=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n];
  const firstPrimes=[];
  for(let n=2;n<=313;n++){if(firstPrimes.every(p=>n%p!==0))firstPrimes.push(n)}
  const residues=firstPrimes.map(p=>shifts.map(h=>h%p));
  function pow(a,b,m) {
    let r=1n;while(b>0n){if(b&1n)r=r*a%m;a=a*a%m;b>>=1n}return r;
  }
  function prime(x){
    if(x<2)return false;
    if(x%2===0)return x===2;
    const n=BigInt(x),h=n-1n;let d=h,k=0;
    while(!(d&1n)){d>>=1n;k++;}
    for(const b of bases){
      if(b%n===0n)continue;
      let a=pow(b%n,d,n);
      if(a===1n||a===h)continue;
      let hit=false;for(let j=1;j<k;j++){a=a*a%n;if(a===h){hit=true;break}}
      if(!hit)return false;
    }
    return true;
  }
  let hist=Array(13).fill(0),min=null,exact=[],examples=[];
  for(const n of targets){
    const covered=new Uint8Array(shifts.length);
    for(let i=0;i<firstPrimes.length;i++){
      const q=firstPrimes[i],r=n%q,rs=residues[i];
      for(let j=0;j<shifts.length;j++)if(rs[j]===r&&n-shifts[j]!==q)covered[j]=1;
    }
    let entries=[],indexed=0;
    for(let j=0;j<shifts.length;j++)if(!covered[j]){
      const delta=shifts[j],p=n-delta;
      if(p>2&&prime(p)){
        entries.push([delta,p]);indexed+=pairs.get(delta).length;
        if(indexed>=12)break;
      }
    }
    hist[Math.min(12,indexed)]++;
    if(indexed<12){exact.push({n,indexed,entries});if(!min||indexed<min.count){min={count:indexed,at:n}}}
    if(examples.length<4)examples.push({n,first:entries.slice(0,2)});
  }
  return {tested:targets.length,hist,min,exact,examples};
}

function neighborPlan(pilot, probe) {
  const M=223092870;
  const used=new Set(pilot.targets.map(n=>n%M)), options=new Map();
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  for(const a of probe.exact.filter(z=>z.indexed<=9))for(const q of [11,13,17,19,23]){
    const step=M/q;
    for(let k=0;k<q;k++){
      const r=a.n%step+k*step;
      if(used.has(r)||options.has(r))continue;
      const units=pilot.shifts.filter(h=>gcd(Math.abs(r-h),M)===1).length;
      const blocked=a.entries.filter(([h])=>gcd(Math.abs(r-h),M)>1).length;
      options.set(r,{residue:r,unitShifts:units,blockedSeedShifts:blocked,anchor:a.n,changedPrime:q});
    }
  }
  const choices=[...options.values()];
  const byUnits=choices.slice().sort((a,b)=>a.unitShifts-b.unitShifts||b.blockedSeedShifts-a.blockedSeedShifts||a.residue-b.residue);
  const byHits=choices.slice().sort((a,b)=>b.blockedSeedShifts-a.blockedSeedShifts||a.unitShifts-b.unitShifts||a.residue-b.residue);
  const selected=byUnits.slice(0,2).concat(byHits.slice(0,2));
  if(new Set(selected.map(z=>z.residue)).size!==4)throw Error("non-disjoint neighborhood");
  const phases=selected.map(a=>{
    const first=pilot.start+((a.residue-pilot.start)%M+M)%M;
    const members=1+Math.floor((pilot.end-first)/M);
    return {...a,first,members,last:first+(members-1)*M};
  });
  return {range:[pilot.start,pilot.end],modulus:M,residuesPresentInPilot:used.size,
          freshConsidered:choices.length,phases,total:phases.reduce((s,a)=>s+a.members,0)};
}

const pilot=runProbe([[2,3,5,7,11,13,17,19,23,29,31,37,41],[2,3,7,17,19,29,31,11,5,13,23,41,53],[2,3,5,7,17,19,29,31,13,23,43,47],[2,3,7,17,19,29,31,5,11,23,41,53]],480);
const summary=checkProbe(pilot.targets,pilot.shifts,pilot.pairs);
const output={interval:[pilot.start,pilot.end],selected:pilot.targets.length,distinctShifts:pilot.shifts.length,clampedAt:12,histogram:summary.hist,minimum:summary.min,belowTwelve:summary.exact,followup:neighborPlan(pilot,summary)};
process.stdout.write(JSON.stringify(output,null,2)+"\n");
