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

function allDiv(n) {
  let out=[1n], left=n;
  for(let q=2n;q*q<=left;q=q===2n?3n:q+2n){
    if(left%q)continue;
    let cnt=0;while(left%q===0n){left/=q;cnt++}
    const base=out.slice();let pow=1n;
    for(let k=0;k<cnt;k++){pow*=q;for(const d of base)out.push(d*pow)}
  }
  if(left>1n)out.push(...out.map(x=>x*left));
  return out.sort((a,b)=>a<b?-1:1)
}
function gcd(a,b){return b?gcd(b,a%b):a}
function inv(a,m){let n=m,x=a,c=0n,d=1n;while(x){let q=n/x;[n,x]=[x,n-q*x];[c,d]=[d,c-q*d]}return n===1n?(c%m+m)%m:null}
function common(all,mask){const points=all.filter((p,i)=>(mask>>i&1)!==0);
  const p=points[0];const difference=points.slice(1).reduce((d,q)=>gcd(d,q-p),0n);
  const rows=[];let checked=0;for(const w of allDiv(difference/5n)){
    const m=5n*w,r=(m-p%m)%m,ri=inv(r,m);
    if(ri===null)continue;
    for(const a of allDiv(w)){checked++;
      const d=w/a,N=5n*a*w+1n;
      const hits=new Set();if(r>0n&&N%r===0n)hits.add(r);
      if(ri>0n&&N%ri===0n)hits.add(N/ri);
      for(const f of hits){
        if(N%f||points.some(p=>(p+f)%m))throw Error("bad family");
        rows.push([a,d,f]);
      }
    }
  }
  return {mask,difference:String(difference),checked,count:rows.length,
    first:rows.map(z=>z.map(String))};
}

function powMod(a,e,n) {
  let x=1n;
  while(e) {
    if(e%2n) x=x*a%n;
    e/=2n;
    a=a*a%n;
  }
  return x;
}
function fits(p, [a0,d0,f0]) {
  const [a,d,f]=[a0,d0,f0].map(BigInt);
  assert.ok(a>0n && d>0n && f>0n && (5n*a*a*d+1n)%f===0n);
  return (p+f)%(5n*a*d)===0n;
}
function replay(official, restricted, complete) {
  const lo=10n**17n,hi=lo+10n**15n;
  const rows=scan(official,lo,hi);
  assert.equal(rows.length,1405);
  const all=rows.filter(row=>!row.fit).map(row=>BigInt(row.p));
  assert.equal(all.length,4);
  const first=all[0];
  assert.equal(first,100058457671172001n);
  const prior=rows.filter(row=>BigInt(row.p)<first);
  assert.equal(prior.length,88);
  assert.ok(prior.every(row=>row.fit));
  const factors=[2,2,2,2,2,3,3,3,5,5,5,7,7,11,13,17,569,13669].map(BigInt);
  for (const q of factors) assert.deepEqual(allDiv(q),[1n,q]);
  assert.equal(factors.reduce((a,b)=>a*b,1n),first-1n);
  assert.equal(powMod(58n,first-1n,first),1n);
  for (const q of new Set(factors)) assert.notEqual(powMod(58n,(first-1n)/q,first),1n);
  const two=[[426,5,149],[50,5719,51099]];
  assert.ok(all.every(p=>two.some(t=>fits(p,t))));
  const period=all.slice(1).reduce((g,p)=>gcd(g,p-first),0n);
  assert.equal(period,2784600n);
  assert.equal(first%period,1n);
  // Any single triple hitting all four has its modulus dividing the common
  // difference and would therefore hit the impossible unit. Hence two is sharp.
  const missingFor=set=>rows.filter(row=>!set.selected.some(t=>fits(BigInt(row.p),t))).map(row=>row.p);
  const seven=missingFor(restricted);
  assert.deepEqual(missingFor(complete),seven);
  assert.equal(seven.length,7);
  const points=seven.map(BigInt);
  const classified=[];
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++)
    classified.push(common(points,(1<<i)|(1<<j)));
  const four=[[426,5,149],[13,598,1299],[50,5719,51099],[3,667,224]];
  assert.ok(points.every(p=>four.some(t=>fits(p,t))));
  const disjoint=[2,4,5,6];
  for(let i=0;i<disjoint.length;i++)for(let j=i+1;j<disjoint.length;j++) {
    const mask=(1<<disjoint[i])|(1<<disjoint[j]);
    assert.equal(classified.find(v=>v.mask===mask).count,0);
  }
  let minimum;
  for(let w=1n;w<=2001n&&!minimum;w++) {
    const modulus=5n*w;
    const r=(modulus-first%modulus)%modulus;
    const s=inv(r,modulus);
    if(s===null)continue;
    for(const a of allDiv(w)) {
      const n=5n*a*w+1n;
      if(n%r===0n) { minimum=[a,w/a,r]; break; }
      if(n%s===0n) { minimum=[a,w/a,n/s]; break; }
    }
  }
  assert.deepEqual(minimum.map(String),["3","667","224"]);
  const m=5n*3n*667n,f=224n,e=134n,v=(first+f)/m,h=v*e-3n;
  const x=3n*v*667n,y=h*v*667n,z=3n*h*667n*first;
  assert.ok(0n<x && x<y && y<z && first<5n*x && 5n*x<=3n*first);
  assert.equal(5n*x*y*z,first*(x*y+x*z+y*z));
  assert.ok(x%v===0n && x%3n===0n && (v+first*3n)%(5n*x-first)===0n);
  return {lower:String(lo),upper:String(hi),masked:rows.length,original_bank_misses:all.map(String),
    first_uncovered_prime:String(first),covered_before_first_gap:prior.length,
    last_covered_before_first_gap:prior.at(-1).p,prime_witness:58,
    factors_of_prime_predecessor:factors.map(String),first_gap_minimum_width:10005,first_gap_minimum_width_triple:minimum.map(String),new_minimum_for_fixed_859:two,
    common_difference_period:String(period),reduced_bank_misses:seven,
    new_minimum_for_either_fixed_reduced_bank:four,
    pairwise_incompatible_inputs:disjoint.map(i=>seven[i]),
    pair_classification:classified,total_parameter_pairs_checked:classified.reduce((n,v)=>n+v.checked,0),
    ordered_solution_of_first_gap:[x,y,z].map(String)};
}
const [official,restricted,complete]=process.argv.slice(2).map(p=>readFileSync(p,"utf8"));
console.log(JSON.stringify(replay(official,JSON.parse(restricted),JSON.parse(complete)),null,2));
