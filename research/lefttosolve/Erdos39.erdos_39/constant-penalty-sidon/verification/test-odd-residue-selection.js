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

const counts={schedules:0,raw_physical_tuples:0,selected_rows:0,selected_labels:0,
 checked_modular_collisions:0,actual_reconstructed_collisions:0,doubled_modulus_records:0,
 selected_modulus_records:0,missing_low_rows:0,missing_high_rows:0,shell_comparisons:0,
 prime_budget_checks:0,choice_by_modulus:{}};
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
  const collisions=[];
  for(const pairs of buckets.values())for(const [a,b] of pairs)for(const [c,d] of pairs){
    const [u,v,x,y]=[a,b,c,d].map(p=>words.get(p));
    if((u===x&&v===y)||(u===y&&v===x))continue;
    ensure(height(a)===height(c)&&height(b)===height(d),'physical heights');
    collisions.push([a,b,c,d]);
  }
  counts.raw_physical_tuples+=collisions.length;
  for(const m of [1,2,4,8,16]){
    const M=2*m,entry=counts.choice_by_modulus[M]||{retained_labels:0,tuples:0,parity_only_records:0,refined_records:0};
    counts.choice_by_modulus[M]=entry;
    const selected=levels.map(ps=>{
      const classes=Array.from({length:m},()=>[]);
      for(const p of ps){const j=Math.floor((p%M)/2);ensure(p%M===2*j+1 && j<m,'odd class');classes[j].push(p);}
      const keep=classes.reduce((a,b)=>a.length>=b.length?a:b);
      ensure(ps.length<=m*keep.length,'supply');
      entry.retained_labels+=keep.length;counts.selected_labels+=keep.length;
      return keep;
    });
    const groups=selected.map(ps=>new Set(ps)),actual=new Set(),expected=new Set();
    for(const [a,b,c,d] of collisions){
      const k=height(a),s=height(b),q=product(mod.slice(0,s+1)),r=product(mod.slice(s+1,k+1));
      if(a%M===c%M && b%M===d%M){
        ensure((a*b-c*d)%(M*q)===0 && (c-a)%(M*r)===0,'general residue chain');
        ensure(M*q<=caps[k]*caps[s] && M*r<=caps[k],'overlap');
        counts.checked_modular_collisions++;
      }
      if(groups[k].has(a)&&groups[k].has(c)&&groups[s].has(b)&&groups[s].has(d))expected.add([a,b,c,d].join(','));
    }
    for(let k=0;k<3;k++)for(let s=0;s<=k;s++){
      const A=caps[k],B=caps[s],q=product(mod.slice(0,s+1)),r=product(mod.slice(s+1,k+1));
      const U=Math.floor(A*B/(M*q)),V=Math.floor(A/(M*r));
      const n=selected[s].length;
      const before=2*Math.floor(A*B/(2*q))*Math.floor(A/(2*r))*n;
      const after=2*U*V*n;
      entry.parity_only_records+=before;entry.refined_records+=after;
      counts.doubled_modulus_records+=before;counts.selected_modulus_records+=after;
      ensure(m*m*after<=before,'rounded coefficient box');
      if(!U) counts.missing_low_rows++;
      if(!V) counts.missing_high_rows++;
      const divs=Array.from({length:2*A*B+1},()=>[]);
      for(const a of selected[k])for(let i=a;i<divs.length;i+=a)divs[i].push(a);
      for(let j=1;j<=U;j++)for(const u of [j,-j])for(let v=1;v<=V;v++)for(const d of selected[s]){
        const w=M*q*u+M*r*v*d;if(!w)continue;
        for(const a of divs[Math.abs(w)])for(const sign of [1,-1]){
          const b=d+sign*w/a,c=a+sign*M*r*v;
          if(!groups[s].has(b)||!groups[k].has(c))continue;
          const [wa,wb,wc,wd]=[a,b,c,d].map(p=>words.get(p));
          if(wa+wb!==wc+wd||(wa===wc&&wb===wd)||(wa===wd&&wb===wc))continue;
          const t=[a,b,c,d].join(',');ensure(!actual.has(t),'nonunique record');
          actual.add(t);
        }
      }
      for(let bits=0;bits<=8;bits++){
        const n=Array.from({length:B+1},(_,x)=>x).filter(p=>p>=2**bits&&isPrime(p)).length;
        ensure((2*U)*(V*n)*(q*r)*bits*m*m<=(A*A)*(B*B),'prime budget');counts.prime_budget_checks++;
      }
      counts.selected_rows++;
    }
    ensure(actual.size===expected.size&&[...actual].every(x=>expected.has(x)),'incomplete reconstruction');
    entry.tuples+=actual.size;counts.actual_reconstructed_collisions+=actual.size;
  }
  counts.schedules++;
}
for(let Y=0;Y<=17;Y++)for(let j=0;j<=8;j++)for(let Q=0;Q<=12;Q++)
 for(const q of [2**Y+1,2**Y+3,2**(Y+1)-1]){
   if(q<=2**Y)continue;
   if(2**(j+1)*q<=2**(Y+Q+1)) ensure(j<Q,'false shell');
   counts.shell_comparisons++;
 }
ensure(counts.raw_physical_tuples===5566 && counts.choice_by_modulus[4].tuples>0,'coverage');
console.log(JSON.stringify(counts));
