function verifyEndpoints(witness, original, plans) {
  const demand = (p, desc) => { if (!p) throw Error(desc); };
  const equal = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const mod = (n,p) => (n%p+p)%p;
  const width = 476;
  const primes=[];
  for (let p=2;p<=163;p++) {
    let isPrime=true;
    for (let h=2;h*h<=p;h++) if (p%h===0) {isPrime=false;break;}
    if (isPrime) primes.push(p);
  }
  demand(primes.pop()===163 && primes.length===37 && primes.at(-1)===157,"prime enumeration");
  const period=primes.reduce((x,p)=>x*BigInt(p),1n);
  const row=original.forms.find(a=>a.cutoff===157), left=BigInt(row.left), right=BigInt(row.right);
  demand(row.prime_index===37 && row.original_table_column===36 && row.length===475 && row.primorial===period.toString(),"original row");
  demand(right-left===476n && equal(witness.endpoints,[row.left,row.right]) && witness.period===row.primorial && witness.shift===(period-left).toString(),"witness endpoints");
  demand(witness.cutoff===157 && witness.prime_index===37 && witness.width===476 && witness.length===475 && equal(witness.primes,primes),"witness header");
  demand(witness.residues.length===37 && witness.divisors.length===475,"witness dimensions");
  const gcd=(a,b)=>{while(b!==0n){const r=a%b;a=b;b=r;}return a;};
  demand(gcd(left,period)===1n && gcd(right,period)===1n,"endpoint gcd");
  for(let i=0;i<37;i++) demand(BigInt(witness.residues[i])===(period-left)%BigInt(primes[i]),"CRT normalization");
  const used=new Set();
  for(let n=1;n<width;n++) {
    const z=left+BigInt(n), q=witness.divisors[n-1], pi=primes.indexOf(q);
    demand(gcd(z,period)>1n && pi>=0 && z%BigInt(q)===0n && n%q===witness.residues[pi],"interior "+n);
    used.add(q);
  }
  let reflectionIdentities=0,reflectionClassTests=0;
  for(let n=1;n<=width;n++) {
    const m=width+1-n;
    demand(m>=1 && m<=width && width+1-m===n && m%2!==n%2,"parity involution");
    for(const p of primes) {
      demand(m%p===mod(477-n%p,p),"reflected residue");
      reflectionIdentities++;
      for(let r=0;r<p;r++) {
        demand((n%p===r)===(m%p===mod(477-r,p)),"class reflection");
        reflectionClassTests++;
      }
    }
  }
  const censuses=plans.map((plan,level)=>{
    const fixed=primes.slice(0,4+level);
    demand(plan.width===width && plan.cutoff===157 && equal(plan.fixed_primes,fixed),"plan header");
    let choices=[[0]];
    for(const p of fixed.slice(1)) choices=choices.flatMap(a=>Array.from({length:p},(_,r)=>[...a,r]));
    const labels=choices.map(rs=>rs.slice(1).join("-")), index=new Map(labels.map((k,i)=>[k,i]));
    const xs=choices.map(rs=>Array.from({length:width},(_,i)=>i+1).filter(n=>rs.every((r,j)=>n%fixed[j]!==r)));
    const bits=xs.map(rr=>rr.reduce((s,n)=>s|(1n<<BigInt(n-1)),0n));
    const negbits=bits.map(b=>~b), reversed=xs.map(rr=>rr.reduce((s,n)=>s|(1n<<BigInt(width-n)),0n));
    let raw=0;
    const out=xs.map(()=>new Set());
    for(let i=0;i<xs.length;i++){
      const first=xs[i][0],last=xs[i].at(-1);
      for(const [b,u,v] of [[bits[i],first,last],[reversed[i],477-last,477-first]]) {
        for(let h=1-u;h<=width-v;h++){
          const image=b<<BigInt(h);
          for(let j=0;j<xs.length;j++) if ((image&negbits[j])===0n) {raw++;out[i].add(j);}
        }
      }
    }
    const groups=[],groupOf=new Array(xs.length).fill(-1);
    for(let i=0;i<xs.length;i++)if(groupOf[i]<0){
       const grp=[...out[i]].filter(j=>out[j].has(i)).sort((a,b)=>labels[a]<labels[b]?-1:labels[a]>labels[b]?1:0);
       demand(grp.includes(i),"reflexivity");
       for(const j of grp){demand(groupOf[j]<0,"overlapping equivalence classes");groupOf[j]=groups.length;}
       groups.push(grp);
    }
    const hasPredecessor=groups.map(()=>false);
    let edges=0;
    for(let i=0;i<xs.length;i++) for(const j of out[i]){
      edges++;
      if(groupOf[i]!==groupOf[j])hasPredecessor[groupOf[j]]=true;
      for(const k of out[j])demand(out[i].has(k),"transitivity");
    }
    const mins=groups.filter((_,g)=>!hasPredecessor[g]).map(g=>g.map(i=>labels[i]));
    demand(plan.profiles===xs.length && raw===plan.all_affine_maps && edges===plan.distinct_directed_edges && groups.length===plan.equivalence_classes,"affine graph census");
    demand(equal(mins,plan.minimal_classes) && equal(mins.map(g=>g[0]),plan.representatives),"minimal-class census");
    const seen=new Set(plan.representatives),sources=new Set(plan.representatives);
    let imageSites=0,identities=0,parameters=0,positive=0,negative=0;
    for(const move of plan.transports) {
      const {source,target,sign,shift,checks}=move, i=index.get(source),j=index.get(target);
      demand(sources.has(source) && !seen.has(target) && out[i].has(j) && (sign===1||sign===-1) && Number.isSafeInteger(shift),"role or affine parameter");
      seen.add(target); if(sign===1)positive++;else negative++;
      for(let t=0;t<fixed.length;t++){demand(mod(sign*(choices[j][t]-shift),fixed[t])===choices[i][t],"pullback of fixed classes");parameters++;}
      for(const n of xs[i]) {
        const m=sign*n+shift;
        demand(m>=1 && m<=width && (bits[j]&(1n<<BigInt(m-1)))!==0n,"surviving site image");
        imageSites++;
        for(const p of primes){demand(mod(sign*(m%p-shift),p)===n%p,"pullback residue");identities++;}
      }
      demand(checks===xs[i].length*primes.length,"per-map cardinality");
    }
    demand(seen.size===xs.length && identities===plan.identities,"total coverage");
    return {fixed_primes:fixed,profiles:xs.length,maps:raw,edges,equivalence_classes:groups.length,source_representatives:sources.size,nonidentity_transports:plan.transports.length,positive_orientation:positive,negative_orientation:negative,fixed_residue_checks:parameters,transported_sites:imageSites,prime_residue_checks:identities};
  });
  return {prime_index:37,cutoff:157,next_prime:163,prime_product:period.toString(),left:left.toString(),right:right.toString(),coprime_endpoints:2,endpoint_distance:476,interior_distances_checked:475,prime_classes:primes.length,witness_divisors_used:used.size,reflection_site_prime_identities:reflectionIdentities,reflection_class_equivalences:reflectionClassTests,plans:censuses};
}

import {readFileSync} from 'node:fs';
import {join} from 'node:path';
const [workerDir] = process.argv.slice(2);
if (!workerDir) throw Error('Pass the path to W843 in checkout 0b5f68aaeff06978d7cfd58ebc235d9aaaed727c');
const json = (path) => JSON.parse(readFileSync(join(workerDir, path), 'utf8'));
const result = verifyEndpoints(json('finite157/witness157.json'), json('finite-witnesses/input.json'), ['seven','eleven'].map(name => json(`finite157/plan-${name}.json`)));
console.log(JSON.stringify(result, null, 2));
