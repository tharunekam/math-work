function verify355(oldText,oldTreeText,old347,extension) {
  const need=(ok,msg)=>{if(!ok)throw Error(msg);};
  const parseBig=s=>JSON.parse(s.replace(/:\s*(\d+)(?=\s*[,}])/g,':"$1"'));
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
  function power(b,e,m){let r=1n;while(e>0n){if(e%2n)r=r*b%m;b=b*b%m;e/=2n;}return r;}
  function fibPair(index,p){if(index===0n)return [0n,1n];const [u,v]=fibPair(index/2n,p);const f=u*((2n*v-u+p)%p)%p,g=(u*u+v*v)%p;return index%2n?[g,(f+g)%p]:[f,g];}
  function pratt(nodes,legacy){
    const known=new Set(["2"]);
    for(const name of Object.keys(nodes).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)){
      const p=BigInt(name),raw=nodes[name],w=BigInt(legacy?raw.witness:raw.g),fs=legacy?raw.factors:raw.f;
      let product=1n;need(w>1n&&w<p&&power(w,p-1n,p)===1n,"Lucas witness");
      for(const [s,ex] of Object.entries(fs)){const q=BigInt(s),e=BigInt(ex);need(known.has(s)&&e>0n,"uncertified factor");product*=q**e;need(gcd(power(w,(p-1n)/q,p)-1n,p)===1n,"Lucas order");}
      need(product===p-1n,"incomplete Lucas factorization");known.add(name);
    }return known;
  }
  function exactWeight(p){const scale=2000n, ref=p**scale, h=((p+1n)/2n)**scale;let low=0n,high=2000n;while(high-low>1n){const mid=(low+high)/2n;if(p**mid*h<=ref)low=mid;else high=mid;}need(p**low*h<=ref&&ref<p**(low+1n)*h,"floor weight");return Number(low);}
  const L=10080,B=L/3, core=parseBig(oldText),oldPrimeSet=pratt(parseBig(oldTreeText),true),newPrimeSet=pratt(extension.pratt,false);
  const seen=new Set(["2"]), all=[], groups=[], baseCount=new Uint16Array(B),baseWeight=new Uint32Array(B),extraCount=new Uint16Array(B),extraWeight=new Uint32Array(B);
  function add(ps,rs,period,counts,weights,declaredWeight,small=false){
    const p=BigInt(ps),r=BigInt(rs);
    need(p>2n&&r>=0n&&r<p&&!seen.has(String(p)),"nonfresh prime or residue");
    const [x,y]=fibPair(BigInt(period),p);
    need(x===0n&&y===1n,"failed full return");
    const w=exactWeight(p);if(declaredWeight!==null)need(w===declaredWeight,"declared weight");
    // Enumerate even Fibonacci values directly. F_(3j) follows a_(j+2) = 4 a_(j+1) + a_j.
    if(small){let a=0,b=2;const q=Number(p),t=Number(r);for(let j=0;j<counts.length;j++){if(a===t){counts[j]++;weights[j]+=w;}[a,b]=[b,(4*b+a)%q];}}
    else{let a=0n,b=2n;for(let j=0;j<counts.length;j++){if(a===r){counts[j]++;weights[j]+=w;}[a,b]=[b,(4n*b+a)%p];}}
    seen.add(String(p));all.push([p,r,w]);
  }
  for(const [q,r] of Object.entries(core)){need(oldPrimeSet.has(q),"old prime");add(q,r,L,baseCount,baseWeight,null);}
  need(Object.keys(core).length===55,"old core size");
  let combined=1;
  for(const rec of old347.groups){
    const k=rec.lift_multiplier;
    need(gcd(BigInt(combined),BigInt(k))===1n,"lift coordinates not independent");
    combined*=k;
    const counts=new Uint16Array(k*B),weights=new Uint32Array(k*B);
    for(const z of rec.assignments){const p=z.p;need(Number.isSafeInteger(p)&&p<1e6&&p%2===1,"small prime range");for(let t=3;t*t<=p;t+=2)need(p%t!==0,"small prime composite");add(p,z.residue,L*k,counts,weights,z.weight,true);}
    groups.push({k,counts,weights});
  }
  need(all.length===347,"old wheel size");
  let oldProduct=1n;for(const [p] of all)oldProduct*=p;let freshProduct=1n;
  for(const z of extension.additions){
    const p=BigInt(z.p);need(newPrimeSet.has(z.p),"extension prime missing proof");
    need(gcd(p,oldProduct*freshProduct)===1n&&L%z.period===0,"coprimality/period");freshProduct*=p;
    add(z.p,z.r,z.period,extraCount,extraWeight,null);
  }
  const hist={},oldHist={},newlyRetired=[],weightsBefore=[],weightsAfter=[];let minimum=Infinity,countIndex=-1,weightIndex=-1,minWeight=Infinity;
  const argCount=[],argWeight=[];
  for(let j=0;j<B;j++){
    let nc=baseCount[j],sw=baseWeight[j];let cArg=[],wArg=[];
    for(const {k,counts,weights} of groups){
      let mc=Infinity,mw=Infinity,ac=0,aw=0;
      for(let h=0;h<k;h++){const u=j+B*h;if(counts[u]<mc){mc=counts[u];ac=h;}if(weights[u]<mw){mw=weights[u];aw=h;}}
      nc+=mc;sw+=mw;cArg.push(ac);wArg.push(aw);
    }
    oldHist[nc]=(oldHist[nc]||0)+1;
    if(nc<3){newlyRetired.push(3*j);need(nc===2&&extraCount[j]>=1,"uncured deficient cell");}
    nc+=extraCount[j];weightsBefore.push(sw);sw+=extraWeight[j];weightsAfter.push(sw);hist[nc]=(hist[nc]||0)+1;
    if(nc<minimum){minimum=nc;countIndex=j;argCount.splice(0,argCount.length,...cArg);}
    if(sw<minWeight){minWeight=sw;weightIndex=j;argWeight.splice(0,argWeight.length,...wArg);}
  }
  function attained(j,coords){let lift=0n,step=1n;for(let i=0;i<groups.length;i++){const k=BigInt(groups[i].k);while(lift%k!==BigInt(coords[i]))lift+=step;step*=k;}const s=BigInt(3*j)+BigInt(L)*lift;const w=all.filter(([p,r])=>fibPair(s,p)[0]===r);return {s:String(s),base:3*j,primes:w.map(a=>String(a[0])),weight:w.reduce((sum,a)=>sum+a[2],0)};}
  const countWitness=attained(countIndex,argCount),weightWitness=attained(weightIndex,argWeight);
  need(minimum===countWitness.primes.length&&minWeight===weightWitness.weight,"lift witnesses");
  need(Object.keys(oldHist)[0]==='2'&&oldHist[2]===72,"old deficit mismatch");
  need(minimum>=3&&Math.min(...weightsBefore)===1200&&minWeight>=1200,"required bounds");
  const partitions=extension.additions.map(z=>({p:z.p,s:newlyRetired.filter(s=>fibPair(BigInt(s),BigInt(z.p))[0]===BigInt(z.r))}));
  need(JSON.stringify(partitions.map(z=>z.s))===JSON.stringify(extension.additions.map(z=>z.covered)),"partition mismatch");
  need(partitions.reduce((a,z)=>a+z.s.length,0)===newlyRetired.length,"overlapping cover");
  return {status:"PASS",oldWheelPrimeCount:347,totalPrimeCount:all.length,distinctNewPrimes:extension.additions.length,newPrattNodes:newPrimeSet.size-1,oldPrattNodes:oldPrimeSet.size-1,combinedPeriod:String(BigInt(L)*BigInt(combined)),originalDeficientEvenBaseClasses:newlyRetired.length,deficientBaseClassesAfter:0,baseMinCountHistogram:hist,oldBaseMinCountHistogram:oldHist,minimumWitnessCount:minimum,attainedCount:countWitness,oldMinimumRoundedWeight:Math.min(...weightsBefore),newMinimumRoundedWeight:minWeight,weightScale:2000,attainedWeight:weightWitness,classesPerAddedPrime:partitions.map(z=>[z.p,z.s.length]),rootProved:false};
}

function checkDiscovery(oldText,old347,adding) {
  const L=10080,old=JSON.parse(oldText.replace(/:\s*(\d+)(?=\s*[,}])/g,':"$1"'));
  const oldNumbers=[2n,...Object.keys(old).map(BigInt),...old347.groups.flatMap(g=>g.assignments.map(v=>BigInt(v.p)))];
  const oldProduct=oldNumbers.reduce((u,v)=>u*v,1n);
  const Euclid=(u,v)=>{while(v)[u,v]=[v,u%v];return u;};
  const pair=n=>{if(n===0)return [0n,1n];const [u,v]=pair(Math.floor(n/2)),a=u*(2n*v-u),b=u*u+v*v;return n%2?[b,a+b]:[a,b];};
  const seen=[],pieces=new Map();let forbidden=oldProduct;
  for(let period=1;period<=L;period++){if(L%period)continue;
    const [f,g]=pair(period);let m=Euclid(f,g-1n),d;
    while(m>1n&&(d=Euclid(m,forbidden))>1n)m/=d;
    if(m<=1n)continue;
    if(Euclid(m,oldProduct)!==1n||seen.some(k=>Euclid(k,m)!==1n)||f%m!==0n||g%m!==1n)throw Error("primitive part disjointness or full period return");
    pieces.set(period,m);seen.push(m);forbidden*=m;
  }
  for(const item of adding){const m=pieces.get(item.period);if(m===undefined||m%BigInt(item.p)!==0n||String(m)!==item.sourceModulus)throw Error("chosen prime does not divide its stripped full-period modulus");}
  return {nontrivialFreshOddPeriodParts:pieces.size,usedPeriods:[...new Set(adding.map(z=>z.period))],sourceModuliFullyStripped:true,fullCompositeModulusReturnsVerified:true,allFreshPartsPairwiseCoprime:true};
}

const {readFileSync} = await import("node:fs");
const {createHash} = await import("node:crypto");
const read=(name)=>readFileSync(new URL(name,import.meta.url));
const cert=JSON.parse(read("./certificate.json"));
const parts=cert.inputs.map(({path,gitBlob})=>{
  const bytes=read(path);
  const digest=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  if(digest!==gitBlob)throw Error("pinned input mismatch "+path);
  return bytes.toString("utf8");
});
const old347=JSON.parse(parts[2]);
const result=verify355(parts[0],parts[1],old347,cert);
result.discovery=checkDiscovery(parts[0],old347,cert.additions);
console.log(JSON.stringify(result,null,2));
