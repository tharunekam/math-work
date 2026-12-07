"use strict";

function gcd(a,b) { while(b) [a,b]=[b,a%b]; return Math.abs(a); }
function lcm(a,b) { return a/gcd(a,b)*b; }
function primes(n) {
  return Array.from({length:n-1},(_,i)=>i+2).filter(p=>{
    for(let f=2;f*f<=p;++f) if(p%f===0) return false;
    return true;
  });
}
function squarefreeData(parts,cut) {
  const out=[{d:1,phi:1,mu:1}];
  for(const p of parts) {
    const fresh=out.filter(z=>p*z.d<=cut).map(z=>({d:p*z.d,phi:(p-1)*z.phi,mu:-z.mu}));
    out.push(...fresh);
  }
  return out.sort((a,b)=>a.d-b.d);
}

function selberg(primeSet,cut,step,origin,length) {
  const allowed=primeSet.filter(p=>step%p!==0);
  const divisors=squarefreeData(allowed,cut);
  const byValue=new Map(divisors.map(z=>[z.d,z]));
  const H=divisors.reduce((h,z)=>lcm(h,z.phi),1);
  const denominator=BigInt(divisors.reduce((s,z)=>s+H/z.phi,0));
  const weights=new Map();
  for(const {d} of divisors) {
    let v=0n;
    for(const y of divisors) if(y.d%d===0)
      v+=BigInt(d*byValue.get(y.d/d).mu*y.mu*(H/y.phi));
    weights.set(d,v);
  }
  if(weights.get(1)!==denominator) throw Error("first Selberg weight");
  const common=divisors.reduce((s,z)=>lcm(s,z.d),1);
  let form=0n, norm=0n;
  for(const [d,wd] of weights) {
    norm+=wd<0n ? -wd : wd;
    for(const [e,we] of weights) form+=wd*we*BigInt(common/lcm(d,e));
  }
  if(form!==BigInt(common*H)*denominator) throw Error("reciprocal G minimizer");
  let survivors=0, squareTotal=0n;
  for(let j=0;j<length;++j) {
    const x=origin+step*j;
    const alive=allowed.every(p=>x%p!==0);
    const sum=divisors.reduce((s,z)=>s+(x%z.d===0?weights.get(z.d):0n),0n);
    if(alive && sum!==denominator) throw Error("pointwise square");
    if(alive) ++survivors;
    squareTotal+=sum*sum;
  }
  if(BigInt(survivors)*denominator*denominator>squareTotal) throw Error("upper sieve count");
  const residual=squareTotal*BigInt(common)-BigInt(length)*form;
  if((residual<0n?-residual:residual)>BigInt(common)*norm*norm) throw Error("counting error");
  return {terms:divisors.length, survivors, sites:length};
}

function bins(X,Y,L,start) {
  const allowed=primes(Y), bands=new Map(), rough=[];
  for(let e=Math.floor(X/2)+1;e<=X;++e) {
    const divisors=allowed.filter(p=>e%p===0);
    if(!divisors.length) { rough.push(e); continue; }
    const label=divisors[divisors.length-1];
    let P=2;while(P*P<=label) P=P*P;
    if(!bands.has(P)) bands.set(P,[]);
    if(allowed.some(p=>p>Math.min(P*P,Y) && e%p===0))throw Error("sieve membership");
    const row=Array.from({length:L},(_,j)=>(Math.ceil(start/e)+j)*e);
    bands.get(P).push({e,label,row});
  }
  let sites=0,checked=0,eligiblePairs=0,restrictedEnergy=0;
  for(const rows of bands.values()) {
    const at=new Map();
    for(const obj of rows) for(const u of obj.row) {
      if(!at.has(u)) at.set(u,[]);
      at.get(u).push(obj);
    }
    sites+=at.size;
    for(const [u,items] of at) {
      const count=new Map();
      for(const {label} of items) {
        if(u%label!==0) throw Error("invalid label at site");
        count.set(label,1+(count.get(label)||0));
      }
      let good=0;
      for(const c of count.values()) {
        if(2*c*count.size>=items.length) good+=c;
        eligiblePairs+=c*(c-1);
      }
      if(good*2<items.length)throw Error("small classes contain majority");
      ++checked;
    }
    const high=[...at].filter(([,v])=>v.length>=2).map(([u])=>u);
    for(const {e,label} of rows) {
      let E=0,target=0;
      const dist=new Map();
      for(const u of high) if(u%label===0) {
        const b=((u%e)+e)%e;
        dist.set(b,1+(dist.get(b)||0));
      }
      for(const [b,c] of dist) {
        E+=c*c; target+=c*(dist.get(2*b%e)||0);
      }
      if(target*target>2*E*E)throw Error("limited-energy Cauchy count");
      restrictedEnergy+=E;
    }
  }
  return {X,Y,L,start,bands:bands.size,rough:rough.length,site_bins:sites,
          majority_checks:checked,common_label_pairs:eligiblePairs,restricted_energy:restrictedEnergy};
}

function main() {
  let configs=0,terms=0,survivors=0,sites=0;
  for(const ps of [[2,3,5,7,11],[3,5,11,13],[5,7,11,13,17]])
    for(const cut of [3,6,12,21,35]) for(const step of [1,3,5,14,25])
      for(const origin of [-239,-1,0,23,161]) {
        const r=selberg(ps,cut,step,origin,137);
        ++configs; terms+=r.terms; survivors+=r.survivors; sites+=r.sites;
      }
  return {exact_selberg:{configurations:configs,weight_terms:terms,survivors,progression_indices:sites},
    prime_bins:[[64,17,10,-213],[96,23,16,2520],[128,31,12,0],[169,43,18,-9500],[220,53,14,43713]]
      .map(args=>bins(...args))};
}

if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={main};
