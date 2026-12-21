// Recover actual nontrivial prime-word collisions, independent of the pair-sum oracle.
// Prime bases and digits use the exact Cilleruelo intervals q < digit < 2*q and radix 4*q.
const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;};
function digitMap(q){
 for(let g=2;g<q;g++){
  let x=1;const all=new Set();for(let e=0;e<q-1;e++){all.add(x);x=x*g%q;}
  if(all.size!==q-1)continue;
  x=1;const digits=new Map();for(let e=0;e<2*q;e++){
   if(e>q)digits.set(x,e);x=x*g%q;
  }if(digits.size!==q-1)throw Error('bad digit base');return digits;
 }throw Error('no primitive root');
}
const product=xs=>xs.reduce((a,b)=>a*b,1);
const tuples=(a,b,c,d)=>[a,b,c,d].join(',');
let schedules=0,rows=0,records=0,divisor_hits=0,plausible=0,physical=0,atLeastOne=0,
  owners=0,survivorWords=0,retainedPairs=0,unionRows=0,topOwners=0,topWords=0,topPairs=0,topReconstructed=0,graphEdges=0,colorWords=0,colorPairs=0,optWords=0,optPairs=0,cohortCount=0,allLevels=0;
for(const mod of [[3,5,7],[3,7,11],[5,7,11],[5,11,13],[7,11,13]])
 for(const caps of [[31,67,109],[43,83,137],[47,97,163]]){
  const primes=Array.from({length:caps.at(-1)+1},(_,i)=>i).filter(x=>prime(x)&&x>Math.max(...mod));
  const H=x=>caps.findIndex(c=>x<=c)+1,level=[[],[],[],[]],words=new Map(),logs=mod.map(digitMap);
  for(const p of primes){
   let x=0,place=1;for(let j=0;j<H(p);j++){x+=place*logs[j].get(p%mod[j]);place*=4*mod[j];}
   words.set(p,x);level[H(p)].push(p);
  }
  const buckets=new Map(),oracle=new Set(),kept=new Set(),oracleOwners=new Set(),checkedOwners=new Set(),oneOracle=new Set(),oneCheck=new Set();
  const word=x=>words.get(x),nt=(a,b,c,d)=>!((word(a)===word(c)&&word(b)===word(d))||
                                             (word(a)===word(d)&&word(b)===word(c)));
  for(const a of primes)for(const b of primes){if(H(b)>H(a))continue;const sum=word(a)+word(b);
   if(!buckets.has(sum))buckets.set(sum,[]);buckets.get(sum).push([a,b]);
  }
  for(const bucket of buckets.values())for(const [a,b] of bucket)for(const [c,d] of bucket){
   if(!nt(a,b,c,d))continue;
   if(H(a)!==H(c)||H(b)!==H(d))throw Error('mismatched collision heights');
   oracle.add(tuples(a,b,c,d));oracleOwners.add(a);if(c<a)oneOracle.add(a);
  }
  for(let k=1;k<=3;k++)for(let s=1;s<=k;s++){
   const A=caps[k-1],B=caps[s-1],q=2*product(mod.slice(0,s)),r=2*product(mod.slice(s,k));
   const U=Math.floor(A*B/q),V=Math.floor(A/r);
   const divs=Array.from({length:2*A*B+1},()=>[]);
   for(const a of level[k])for(let i=a;i<divs.length;i+=a)divs[i].push(a);
   const big=new Set(level[k]),small=new Set(level[s]),rowOwners=new Set();
   for(let j=1;j<=U;j++)for(const u of [j,-j])for(let v=1;v<=V;v++)for(const d of small){
    records++;const w=q*u+r*v*d;if(w===0)continue;
    for(const a of divs[Math.abs(w)]){
     divisor_hits++;for(const sign of [1,-1]){
      const b=d+sign*w/a,c=a+sign*r*v;
      if(!small.has(b)||!big.has(c))continue;plausible++;
      if(word(a)+word(b)!==word(c)+word(d)||!nt(a,b,c,d))continue;
      const key=tuples(a,b,c,d);
      if(kept.has(key))throw Error('one physical tuple reconstructed twice');
      kept.add(key);rowOwners.add(a);checkedOwners.add(a);if(sign===-1){if(!(c<a))throw Error("negative direction");oneCheck.add(a);topReconstructed++;}
     }
    }
   }
   rows++;unionRows+=rowOwners.size;
  }
  if(kept.size!==oracle.size||[...oracle].some(x=>!kept.has(x)))throw Error('physical set mismatch');
  if(oracleOwners.size!==checkedOwners.size||[...oracleOwners].some(x=>!checkedOwners.has(x)))throw Error('owner mismatch');
  const surviving=[...new Set(primes.filter(x=>!checkedOwners.has(x)).map(word))],sums=new Set();
  for(let i=0;i<surviving.length;i++)for(let j=i;j<surviving.length;j++){
   const z=surviving[i]+surviving[j];if(sums.has(z))throw Error('surviving word collision');sums.add(z);
  }
  if(oneOracle.size!==oneCheck.size||[...oneOracle].some(a=>!oneCheck.has(a)))throw Error('one-sided owner mismatch');
  const oneWords=[...new Set(primes.filter(x=>!oneCheck.has(x)).map(word))],oneSums=new Set();
  for(let i=0;i<oneWords.length;i++)for(let j=i;j<oneWords.length;j++){
   const z=oneWords[i]+oneWords[j];if(oneSums.has(z))throw Error('one-sided surviving collision');oneSums.add(z);
  }
  if(oneWords.length<surviving.length)throw Error('loss after narrower erasure');
  topOwners+=oneCheck.size;topWords+=oneWords.length;topPairs+=oneSums.size;
  const byLevel=level.slice(1).map(ps=>[...new Set(ps.map(word))]);
  const edges=[new Set(),new Set(),new Set()],coh=[[],[],[]];
  for(const tuple of oracle){
   const [a,b,c,d]=tuple.split(',').map(Number),k=H(a)-1;
   const x=word(a),y=word(c);
   if(x===y||H(a)!==H(c))throw Error('invalid collision graph edge');
   edges[k].add([Math.min(x,y),Math.max(x,y)].join(','));
  }
  const selectedHeavy=[],selectedOpt=[];
  for(let k=0;k<3;k++){
   const pool=byLevel[k],n=pool.length,ids=new Map(pool.map((v,i)=>[v,i])),bits=Array.from({length:n},()=>0);
   if(n>25)throw Error('bit-mask width');
   for(const edge of edges[k]){const [x,y]=edge.split(',').map(Number),a=ids.get(x),b=ids.get(y);bits[a]|=1<<b;bits[b]|=1<<a;}
   const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
   const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>pop(bits[b])-pop(bits[a])||a-b);
   const colors=Array(n).fill(-1),classes=[];
   for(const i of order){let bad=0;for(let j=0;j<n;j++)if((bits[i]&(1<<j))&&colors[j]>=0)bad|=1<<colors[j];
    let c=0;while(bad&(1<<c))c++;colors[i]=c;if(!classes[c])classes[c]=[];classes[c].push(i);}
   const best=classes.slice().sort((a,b)=>b.length-a.length)[0]||[];
   if(n>classes.length*best.length)throw Error('pigeonhole');
   const memo=new Map([[0,0]]);
   function optimal(mask){if(memo.has(mask))return memo.get(mask);
    const first=31-Math.clz32(mask&-mask),bit=1<<first,rest=mask^bit;
    const skip=optimal(rest),take=bit|optimal(rest&~bits[first]),ans=pop(take)>pop(skip)?take:skip;
    memo.set(mask,ans);return ans;
   }
   const bestMask=optimal((1<<n)-1);
   const ix=[];for(let i=0;i<n;i++)if(bestMask&(1<<i)){if(bits[i]&bestMask)throw Error('not independent');ix.push(i);}
   if(ix.length<best.length)throw Error('maximum independent selection');
   graphEdges+=edges[k].size;cohortCount+=n;allLevels++;
   selectedHeavy.push(...best.map(i=>pool[i]));selectedOpt.push(...ix.map(i=>pool[i]));
  }
  function certify(vals){const sums=new Set();
   for(let i=0;i<vals.length;i++)for(let j=i;j<vals.length;j++){const z=vals[i]+vals[j];if(sums.has(z))throw Error('graph selection fails Sidon');sums.add(z);}
   return sums.size;
  }
  colorWords+=selectedHeavy.length;optWords+=selectedOpt.length;
  colorPairs+=certify(selectedHeavy);optPairs+=certify(selectedOpt);
  physical+=kept.size;owners+=checkedOwners.size;survivorWords+=surviving.length;
  retainedPairs+=sums.size;schedules++;if(kept.size)atLeastOne++;
 }
if(!physical||!retainedPairs)throw Error('vacuous test');
console.log(JSON.stringify({schedules,nonempty_schedules:atLeastOne,height_rows:rows,oriented_records:records,
 divisor_hits,eligible_prime_completions:plausible,exact_physical_ordered_collisions:physical,per_row_owners:unionRows,
 distinct_owners:owners,distinct_surviving_words:survivorWords,distinct_surviving_unordered_sums:retainedPairs,one_sided_tuples:topReconstructed,one_sided_owners:topOwners,one_sided_surviving_words:topWords,one_sided_surviving_unordered_sums:topPairs,cohort_levels:allLevels,unique_candidate_words:cohortCount,distinct_graph_edges:graphEdges,heavy_color_words:colorWords,heavy_color_sums:colorPairs,maximum_independent_words:optWords,maximum_independent_sums:optPairs}));