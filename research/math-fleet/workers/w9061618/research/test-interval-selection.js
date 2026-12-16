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
const counts={rectangles:0,endpoint_comparisons:0,every_bin_membership:0,explicit_unit_shells:0,
 schedules:0,physical_ordered_collisions:0,same_bin_physical_collisions:0,
 heaviest_cohorts:0,heavy_cohort_members:0,heavy_collisions:0,empty_by_low:0,empty_by_high:0};
for (const m of [1,2,3,4,5,8,16]) for(let h=1;h<=16;h++) for(let l=1;l<=16;l++){
  const A=m*h,B=m*l,low=(h-1)*B+A*(l-1);
  for(let p=1;p<=A;p++) {
    const i=Math.floor((p-1)/h); ensure(i<m && i*h<p && p<=i*h+h,'index');
    counts.every_bin_membership++;
  }
  ensure(m*Math.floor(low/2)<A*B,'threshold');
  for(let i=0;i<m;i++)for(let j=0;j<m;j++){
    const high=[i*h+1,(i+1)*h],small=[j*l+1,(j+1)*l];
    for(const a of high)for(const c of high)for(const b of small)for(const d of small){
      ensure(Math.abs(a*b-c*d)<=low && Math.abs(c-a)<=h-1,'sharp integer widths');
      counts.endpoint_comparisons++;
    }
    counts.rectangles++;
  }
}
for(let X=2;X<=18;X++)for(let Z=2;Z<=18;Z++){
  const A=2**X,B=2**Z,h=A/4,l=B/4,L=A*B/4;
  ensure((h-1)*B+A*(l-1)<2*L,'first shell');
  counts.explicit_unit_shells++;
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
  const collisions=[];
  for(const pairs of buckets.values())for(const [a,b] of pairs)for(const [c,d] of pairs){
    const [u,v,x,y]=[a,b,c,d].map(p=>words.get(p));
    if((u===x&&v===y)||(u===y&&v===x))continue;
    ensure(height(a)===height(c)&&height(b)===height(d),'physical heights');
    collisions.push([a,b,c,d]);
  }
  counts.physical_ordered_collisions+=collisions.length;
  for(const m of [1,2,4,8,16]){
    const span=caps.map(cap=>Math.ceil(cap/m)), bin=p=>Math.floor((p-1)/span[height(p)]);
    const chosen=levels.map((ps,k)=>{
      const classes=Array.from({length:m},()=>[]);
      for(const p of ps)classes[bin(p)].push(p);
      const best=classes.reduce((s,t)=>s.length>=t.length?s:t);
      ensure(m*best.length>=ps.length,'heavy');
      counts.heaviest_cohorts++;counts.heavy_cohort_members+=best.length;
      return new Set(best);
    });
    const rows=new Set();
    for(const [a,b,c,d] of collisions){
      if(bin(a)!==bin(c)||bin(b)!==bin(d))continue;
      const k=height(a),s=height(b),h=span[k],l=span[s],A=m*h,B=m*l;
      const q=product(mod.slice(0,s+1)),r=product(mod.slice(s+1,k+1));
      ensure(a*b!==c*d && a!==c,'distinctness');
      ensure((a*b-c*d)%(2*q)===0&&(a-c)%(2*r)===0,'residues');
      ensure(2*q<=(h-1)*B+A*(l-1)&&2*r<=h-1&&m*q<A*B,'actual collision violates bound');
      counts.same_bin_physical_collisions++;
      if(chosen[k].has(a)&&chosen[k].has(c)&&chosen[s].has(b)&&chosen[s].has(d))counts.heavy_collisions++;
      rows.add(k+','+s);
    }
    for(let k=0;k<3;k++)for(let s=0;s<=k;s++){
      const h=span[k],l=span[s],A=m*h,B=m*l;
      const q=product(mod.slice(0,s+1)),r=product(mod.slice(s+1,k+1));
      if(2*q>(h-1)*B+A*(l-1)){ensure(!rows.has(k+','+s),'low contradiction');counts.empty_by_low++;}
      if(2*r>h-1){ensure(!rows.has(k+','+s),'high contradiction');counts.empty_by_high++;}
    }
  }
  counts.schedules++;
}
ensure(counts.physical_ordered_collisions===5566 && counts.heavy_collisions>0,'coverage');
console.log(JSON.stringify(counts));
