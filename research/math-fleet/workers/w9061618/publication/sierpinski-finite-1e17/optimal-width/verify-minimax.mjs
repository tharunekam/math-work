import {readFileSync} from "node:fs";
import assert from "node:assert/strict";

function scan(lean, lo, hi) {
  const maskText=lean.match(/def masks : List \(ℕ × ℕ\) := \[([^\]]+)\]/)[1];
  const bankText=lean.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([\s\S]*?)\]/)[1];
  const masks=[...maskText.matchAll(/\((\d+),(\d+)\)/g)].map(([,qText,bitText])=>{
    const q=Number(qText), bits=BigInt(bitText);
    const residues=Array.from({length:q},(_,r)=>Number(bits>>BigInt((278460*r+1)%q)&1n));
    return {q,residues};
  });
  const bank=[...bankText.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>{
    const [a,d,f]=m.slice(1).map(Number), modulus=5*a*d;
    if(!(a>0&&d>0&&f>0&&(5*a*a*d+1)%f===0&&Number.isSafeInteger(modulus*278460+f+1)))
      throw Error("bad or unrepresentable family");
    return {a,d,f,modulus};
  }).sort((a,b)=>a.f-b.f);
  if(masks.length!==25 || bank.length!==859)throw Error("source shape");
  // First five congruences form pairwise-coprime progression classes in k, p=278460k+1.
  let stride=1, classes=[0];
  for(const m of masks.slice(0,5)) {
    const next=[];
    for(const r of classes) for(let t=0;t<m.q;t++) {
      const n=r+t*stride;
      if(m.residues[n%m.q])next.push(n);
    }
    classes=next;stride*=m.q;
  }
  const mul=278460n;
  const kmin=Number((lo-1n)/mul), kmax=Number((hi-1n)/mul);
  if(!Number.isSafeInteger(kmax))throw Error("out of exact k range");
  const skip=Math.floor(kmin/stride), width=Math.floor(kmax/stride)-skip+2;
  const words=masks.slice(5).map(({q,residues})=>{
    const mask=(1n<<BigInt(width))-1n;
    const count=Math.ceil(width/q), repeat=((1n<<BigInt(count*q))-1n)/((1n<<BigInt(q))-1n);
    return {q,words:Array.from({length:q},(_,r)=>{
      let cycle=0n;
      for(let j=0;j<q;j++)if(residues[(r+(stride%q)*j)%q])cycle|=1n<<BigInt(j);
      return cycle*repeat&mask;
    })};
  });
  const rows=[];
  for(const residue of classes) {
    const base=residue+skip*stride;
    const top=Math.floor((kmax-base)/stride);
    if(top<0)continue;
    let b=(1n<<BigInt(top+1))-1n;
    for (const word of words){b&=word.words[base%word.q];if(!b)break}
    while(b) {
      const one=b&-b;
      b^=one;
      const j=one.toString(2).length-1;
      const k=base+j*stride;
      const p=mul*BigInt(k)+1n;
      if(p<=lo||p>hi)continue;
      const fam=bank.find(({modulus,f})=>(278460*(k%modulus)+1+f)%modulus===0);
      rows.push({p:String(p),fit:fam?[fam.a,fam.d,fam.f]:null});
    }
  }
  return rows.sort((a,b)=>BigInt(a.p)<BigInt(b.p)?-1:1);
}

function minWidths(inputs) {
  const limit=6030;
  const maxPrime=Math.ceil(Math.sqrt(5*limit*limit+1));
  const primes=[], sieve=new Uint8Array(maxPrime+1);
  for(let q=2;q<=maxPrime;q++)if(!sieve[q]){primes.push(q);for(let j=q*q;j<=maxPrime;j+=q)sieve[j]=1}
  function divisors(v){
    let xs=[1],n=v;
    for(let q of primes){if(q*q>n)break;if(n%q)continue;
      const base=xs.slice();let h=1;
      while(n%q===0){n/=q;h*=q;for(const z of base)xs.push(h*z)}
    }
    if(n>1)xs.push(...xs.map(v=>v*n));
    return xs;
  }
  const G=(a,b)=>b?G(b,a%b):a;
  const pop=inputs.map(n=>({p:n,k:Number((BigInt(n)-1n)/278460n)}));
  let active=pop, best=0, top=[], upper=0, upperTop=[];
  const buckets=new Map(), witnesses=[],anchors=new Map();
  for(let w=1;w<=limit&&active.length;w++){
    const m=5*w, shared=G(m,278460), viable=new Map();
    for(let a of divisors(w)){
      for(let f of divisors(5*a*w+1)){
        const r=(m-f%m)%m;
        if((r-1)%shared)continue;
        if(!viable.has(r)||viable.get(r)[2]>f)viable.set(r,[a,w/a,f]);
      }
    }
    if(!viable.size)continue;
    const next=[];
    for(const row of active) {
      const rem=(278460*(row.k%m)+1)%m,tri=viable.get(rem);
      if(!tri){next.push(row);continue}
      const [a,d,f]=tri;const p=BigInt(row.p),A=BigInt(a),D=BigInt(d),F=BigInt(f);
      const v=(p+F)/(5n*A*D),e=(5n*A*A*D+1n)/F,h=v*e-A;
      const x=A*v*D,y=h*v*D,z=A*h*D*p;
      if(!(p+F===5n*A*D*v&&5n*A*A*D+1n===e*F&&0n<x&&x<y&&y<z&&5n*x*y*z===p*(x*y+x*z+y*z)&&
        p<5n*x&&5n*x<=3n*p&&x%v===0n&&x%A===0n&&(v+p*A)===(5n*x-p)*h))throw Error("weighted identity");
      if(w>best){best=w;top=[]}if(w===best)top.push([row.p,...tri]);
      if(p>10n**15n){if(w>upper){upper=w;upperTop=[]}if(w===upper)upperTop.push([row.p,...tri])}
      const k=tri.join(",");if(!anchors.has(k))anchors.set(k,[a,d,f,row.p]);witnesses.push([row.p,w,tri]);
      buckets.set(w,(buckets.get(w)||0)+1);
    }active=next;
  }
  if(active.length)throw Error("incomplete");
  return {best,top,upper,upperTop,hist:[...buckets],bank:[...anchors.values()],witnesses};
}

function buildCover(inputs) {
  const limit=2369;
  const maxPrime=Math.ceil(Math.sqrt(5*limit*limit+1));
  const primes=[], sieve=new Uint8Array(maxPrime+1);
  for(let q=2;q<=maxPrime;q++)if(!sieve[q]){primes.push(q);for(let j=q*q;j<=maxPrime;j+=q)sieve[j]=1}
  function divisors(v){
    let xs=[1],n=v;
    for(let q of primes){if(q*q>n)break;if(n%q)continue;
      const base=xs.slice();let h=1;
      while(n%q===0){n/=q;h*=q;for(const z of base)xs.push(h*z)}
    }
    if(n>1)xs.push(...xs.map(v=>v*n));
    return xs;
  }
  const G=(a,b)=>b?G(b,a%b):a;

  const ks=inputs.map(p=>Number((BigInt(p)-1n)/278460n));
  const hits=[], owners=Array.from({length:inputs.length},()=>[]), families=[];
  for(let w=1;w<=limit;w++) {
    const m=5*w,g=G(m,278460), byResidue=new Int32Array(m);byResidue.fill(-1);
    for(const a of divisors(w))for(const f of divisors(5*a*w+1)) {
      const r=(m-f%m)%m;if((r-1)%g)continue;
      let id=byResidue[r];
      if(id<0) {id=families.length;byResidue[r]=id;families.push([a,w/a,f]);hits.push([])}
      else if(f<families[id][2]) families[id]=[a,w/a,f];
    }
    if(!byResidue.some(x=>x>=0))continue;
    for(let i=0;i<ks.length;i++){
      const id=byResidue[(278460*(ks[i]%m)+1)%m];
      if(id>=0){hits[id].push(i);owners[i].push(id)}
    }
  }
  const wt=Int32Array.from(hits,v=>v.length),touched=new Uint8Array(inputs.length),chosen=[];
  let remaining=inputs.length;
  while(remaining){let win=-1,best=0;for(let id=0;id<wt.length;id++) if(wt[id]>best){best=wt[id];win=id}
    if(win<0)throw Error("cover missing");
    chosen.push(win);
    for(const i of hits[win])if(!touched[i]){touched[i]=1;remaining--;for(const id of owners[i])wt[id]--}
  }
  const mult=new Int32Array(inputs.length);for(const id of chosen)for(const i of hits[id])mult[i]++;
  for(let j=chosen.length-1;j>=0;j--){const id=chosen[j];if(hits[id].every(i=>mult[i]>1)){chosen.splice(j,1);for(const i of hits[id])mult[i]--}}
  return {candidate_classes:families.length,nonempty_classes:hits.filter(v=>v.length).length,
    width:11845,cover:chosen.map(id=>families[id]),coverage_incidences:owners.reduce((n,arr)=>n+arr.length,0),
    private_inputs:chosen.map(id=>inputs[hits[id].find(i=>mult[i]===1)])};
}

function powMod(a,e,n){let v=1n;while(e){if(e%2n)v=v*a%n;e/=2n;a=a*a%n}return v}

function report(pop,individual,chosen) {
  const n=87337415725560001n;
  const fs=[2,2,2,2,2,2,3,3,5,5,5,5,7,11,13,17,14256563].map(BigInt);
  for(const q of new Set(fs))for(let d=2n;d*d<=q;d++)assert.notEqual(q%d,0n);
  assert.equal(fs.reduce((a,b)=>a*b,1n),n-1n);
  assert.equal(powMod(19n,n-1n,n),1n);
  for(const q of new Set(fs))assert.notEqual(powMod(19n,(n-1n)/q,n),1n);
  assert.deepEqual(individual.top,[[String(n),2369,1,209409]]);
  assert.deepEqual(individual.upperTop,individual.top);
  assert.equal(individual.best,2369);
  assert.equal(individual.upper,2369);
  assert.equal(pop.length,136896);
  assert.equal(chosen.cover.length,494);
  let maxFound=0;
  const bank=chosen.cover.map(([a,d,f])=>{
    const m=5*a*d;maxFound=Math.max(m,maxFound);
    assert.equal((5*a*a*d+1)%f,0);return {a,d,f,m};
  });
  assert.equal(maxFound,11845);
  for(const v of pop){
    const p=BigInt(v),k=Number((p-1n)/278460n);
    const t=bank.find(z=>(278460*(k%z.m)+1+z.f)%z.m===0);
    assert.ok(t);
    const a=BigInt(t.a),d=BigInt(t.d),f=BigInt(t.f),e=(5n*a*a*d+1n)/f, quotient=(p+f)/(5n*a*d);
    const h=quotient*e-a,x=a*quotient*d,y=h*quotient*d,z=a*h*d*p;
    assert.ok(0n<x&&x<y&&y<z&&p<5n*x&&5n*x<=3n*p);
    assert.equal(5n*x*y*z,p*(x*y+x*z+y*z));
    assert.equal(quotient+p*a,(5n*x-p)*h);
    assert.ok(x%a===0n&&x%quotient===0n);
  }
  return {original_proof_blob:"4ad8376080b3ef3fe8676209c38dd35a551238f7",in_inclusive_window:pop.length,
    in_registered_window:pop.filter(p=>BigInt(p)>10n**15n).length,bank_size:chosen.cover.length,
    optimum_maximum_width:11845,unique_extremizer:String(n),extremal_triple:[2369,1,209409],
    minimum_width_factor_complement:134,extremizer_lucas_witness:19,extremizer_predecessor_factors:fs.map(String),
    admissible_residue_classes:chosen.candidate_classes,nonempty_classes:chosen.nonempty_classes,
    point_class_incidences:chosen.coverage_incidences,optimal_width_histogram:individual.hist.map(([w,c])=>[5*w,c]),
    bank:chosen.cover,private_point_of_each_selected_family:chosen.private_inputs};
}

const official=readFileSync(process.argv[2],"utf8");
const inputs=scan(official,1n,10n**17n).map(v=>v.p);
console.log(JSON.stringify(report(inputs,minWidths(inputs),buildCover(inputs)),null,2));
