// Check both geometric width bounds on exact integer intervals and on genuine
// repeated mixed-radix sums built from prime residues and primitive roots.
function ensure(ok, message) { if (!ok) throw Error(message); }
function isPrime(n) {
  if (n < 2) return false;
  for (let d=2;d*d<=n;d++) if (n%d===0) return false;
  return true;
}
function digitMap(q) {
  for (let g=2;g<q;g++) {
    let x=1;
    const residues=new Set(), digits=new Map();
    for (let e=0;e<q-1;e++) { residues.add(x); x=x*g%q; }
    if (residues.size!==q-1) continue;
    x=1;
    for (let e=0;e<2*q;e++) { if (e>q) digits.set(x,e); x=x*g%q; }
    ensure(digits.size===q-1,'digit coverage');
    return digits;
  }
  throw Error('no primitive root');
}

const total={schedules:0,auxiliary_schedules:0,eligible_labels:0,excluded_dividing_labels:0,old_equal_sum_checks:0,
  ordered_tagged_collisions:0,reconstructed:0,all_records:0,aligned_products:0,independent_spacing_checks:0,
  tagged_rows:0,prime_charge_tests:0,full_cohort_cases:0,individually_different_residues:0};
function logMap(q){
 for(let g=2;g<q;g++){
  const m=new Map();let x=1;for(let j=0;j<q-1;j++){m.set(x,j);x=x*g%q;}
  if(m.size===q-1)return m;
 }
 throw Error('no generator');
}
const product=xs=>xs.reduce((a,b)=>a*b,1);
for(const mod of [[3,5,7],[3,7,11],[5,7,11],[5,11,13],[7,11,13]])
 for(const caps of [[31,67,109],[43,83,137],[47,97,163]]){
  const levels=[[],[],[]],words=new Map(),buckets=new Map(),digits=mod.map(digitMap);
  const height=p=>caps.findIndex(A=>p<=A);
  for(let p=2;p<=caps[2];p++)if(p>Math.max(...mod)&&isPrime(p)){
    const k=height(p);let place=1,v=0;
    for(let i=0;i<=k;i++){v+=place*digits[i].get(p%mod[i]);place*=4*mod[i];}
    words.set(p,v);levels[k].push(p);
  }
  for(const [a,u] of words)for(const [b,v] of words){
    if(height(b)>height(a))continue;
    const z=u+v;if(!buckets.has(z))buckets.set(z,[]);buckets.get(z).push([a,b]);
  }
  for(const P of [5,7,11,13,17,19,23,29,31,37,41,43]){
    if(mod.includes(P))continue;
    const digit=logMap(P),pools=levels.map(xs=>xs.filter(p=>p!==P)),all=pools.flat(),B=P-1,R=2*B;
    const w=p=>R*words.get(p)+digit.get(p%P),oracle=new Set(),actual=new Set(),bs=new Map();
    total.excluded_dividing_labels+=words.size-all.length;total.eligible_labels+=all.length;
    if(all.length===words.size)total.full_cohort_cases++;
    for(const a of all)for(const b of all){
      if(words.get(a)<words.get(b)){ensure(w(a)+B<w(b),'spacing');total.independent_spacing_checks++;}
      if(height(a)<height(b))continue;
      const z=w(a)+w(b);if(!bs.has(z))bs.set(z,[]);bs.get(z).push([a,b]);
    }
    for(const pairs of bs.values())for(const [a,b] of pairs)for(const [c,d] of pairs){
      ensure(words.get(a)+words.get(b)===words.get(c)+words.get(d),'word projection');
      ensure(a*b%P===c*d%P,'product projection');total.old_equal_sum_checks++;
      if((w(a)===w(c)&&w(b)===w(d))||(w(a)===w(d)&&w(b)===w(c)))continue;
      ensure(height(a)===height(c)&&height(b)===height(d),'height projection');
      oracle.add([a,b,c,d].join(','));
      total.aligned_products++;if(a%P!==c%P||b%P!==d%P)total.individually_different_residues++;
    }
    for(let k=0;k<3;k++)for(let s=0;s<=k;s++){
      const A=caps[k],Z=caps[s],q=2*P*product(mod.slice(0,s+1)),r=2*product(mod.slice(s+1,k+1)),
        U=Math.floor(A*Z/q),V=Math.floor(A/r),big=new Set(pools[k]),small=new Set(pools[s]);
      const divs=Array.from({length:2*A*Z+1},()=>[]);
      for(const a of pools[k])for(let i=a;i<divs.length;i+=a)divs[i].push(a);
      for(let u=1;u<=U;u++)for(const z of [u,-u])for(let v=1;v<=V;v++)for(const d of pools[s]){
        const n=q*z+r*v*d;total.all_records++;if(!n)continue;
        for(const a of divs[Math.abs(n)])for(const e of [1,-1]){
          const b=d+e*n/a,c=a+e*r*v;
          if(!small.has(b)||!big.has(c)||w(a)+w(b)!==w(c)+w(d))continue;
          if((w(a)===w(c)&&w(b)===w(d))||(w(a)===w(d)&&w(b)===w(c)))continue;
          const key=[a,b,c,d].join(',');ensure(!actual.has(key),'duplicate record');actual.add(key);
        }
      }
      for(let bits=0;bits<=7;bits++){
       const ps=Array.from({length:Z+1},(_,i)=>i).filter(p=>p>=2**bits&&isPrime(p)).length;
       const base=product(mod.slice(0,k+1));
       ensure(2*U*V*ps*base*bits*P<=A*A*Z*Z,'single prime charge');total.prime_charge_tests++;
      }
      total.tagged_rows++;
    }
    ensure(actual.size===oracle.size&&[...oracle].every(k=>actual.has(k)),'missed physical owner');
    total.ordered_tagged_collisions+=oracle.size;total.reconstructed+=actual.size;total.auxiliary_schedules++;
  }
  total.schedules++;
 }
ensure(total.ordered_tagged_collisions>0&&total.individually_different_residues>0,'vacuous run');
console.log(JSON.stringify(total));