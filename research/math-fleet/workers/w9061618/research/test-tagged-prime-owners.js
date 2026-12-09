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
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function range(n){return Array.from({length:n},(_,i)=>i);}
function make(M){
 if(M===4)return [[0,2,5,7],[0,1,10,11],[0,4,8,12]];
 if(M===6)return [[0,1,14,15,28,29],[0,2,4,7,9,11],[0,6,12,18,24,30]];
 const h=M%2?(M+1)/2:M%4===0?M/2+1:M/2+2;
 ensure(h>0&&h+2<=M&&2*h>=M&&gcd(M,h)===1,'parameter');
 return [range(M).map(r=>h*r),range(M).map(r=>M*r),range(M).map(r=>r<h?r:M*h+r)];
}
const counts={schedules:0,tagged_encodings:0,hard_height_rows:0,ordered_physical_hard_collisions:0,
 exact_reconstructed:0,oriented_records:0,large_divisor_hits:0,zero_physical_hard_rows:0,
 projected_equal_sums:0,old_trivial_new_nontrivial:0,per_modulus:{}};
const L=n=>Math.max(0,Math.floor(5*n/12)-1),D=n=>Math.max(0,Math.floor(5*n/12)-8);
const hard=(x,y)=>x>=24&&y>=12&&y+1<=L(x)+L(y)&&2*(L(x)+L(y))>x+D(x);
const color=x=>((BigInt(x)**3n).toString(2).length-1)%3;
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
  for(const vols of [[2000000,2856295,4079211],[24234914,34611032,49429659],[143981541,205626880,293665518]]){
   for(const options of [[4,0],[5,0],[6,0],[7,0],[8,0],[10,0],[12,0],[16,0],[32,0],[8,1],[10,1],[12,1],[16,1],[32,1],[64,1]]){
    const [M,compressOdd]=options,K=compressOdd?M/2:M;
    if(mod.some(q=>gcd(q,M)!==1))continue;
    const codes=make(K),R=2*K*(K-1)+1,t=p=>codes[color(vols[height(p)])][compressOdd?Math.floor((p%M)/2):p%M],w=p=>R*words.get(p)+t(p);
    const key=M+(compressOdd?"-odd":"-all"),data=counts.per_modulus[key]||{cohorts:0,collisions:0,records:0};counts.per_modulus[key]=data;
    const aug=new Map(),oracle=new Set(),recovered=new Set(),rowsWith=new Set();
    for(const a of words.keys())for(const b of words.keys()){
      if(height(b)>height(a))continue;
      const z=w(a)+w(b);if(!aug.has(z))aug.set(z,[]);aug.get(z).push([a,b]);
    }
    for(const bucket of aug.values())for(const [a,b] of bucket)for(const [c,d] of bucket){
      ensure(words.get(a)+words.get(b)===words.get(c)+words.get(d),'original projection');
      counts.projected_equal_sums++;
      if((w(a)===w(c)&&w(b)===w(d))||(w(a)===w(d)&&w(b)===w(c)))continue;
      const k=height(a),s=height(b);
      ensure(k===height(c)&&s===height(d),'failed height alignment');
      if(!hard(vols[k],vols[s]))continue;
      ensure(a%M===c%M&&b%M===d%M&&a*b!==c*d&&a!==c&&b!==d,'owner alignment');
      if((words.get(a)===words.get(c)&&words.get(b)===words.get(d))||
         (words.get(a)===words.get(d)&&words.get(b)===words.get(c)))counts.old_trivial_new_nontrivial++;
      oracle.add([a,b,c,d].join(','));rowsWith.add(k+','+s);
    }
    for(let k=0;k<3;k++)for(let s=0;s<=k;s++){
      if(!hard(vols[k],vols[s]))continue;counts.hard_height_rows++;
      if(!rowsWith.has(k+','+s))counts.zero_physical_hard_rows++;
      const A=caps[k],B=caps[s],q=M*product(mod.slice(0,s+1)),r=M*product(mod.slice(s+1,k+1));
      const U=Math.floor(A*B/q),V=Math.floor(A/r),big=new Set(levels[k]),small=new Set(levels[s]);
      const divs=Array.from({length:2*A*B+1},()=>[]);
      for(const a of levels[k])for(let n=a;n<divs.length;n+=a)divs[n].push(a);
      for(let j=1;j<=U;j++)for(const u of [j,-j])for(let v=1;v<=V;v++)for(const d of levels[s]){
        counts.oriented_records++;data.records++;
        const z=q*u+r*v*d;if(!z)continue;
        for(const a of divs[Math.abs(z)])for(const sign of [1,-1]){
          counts.large_divisor_hits++;
          const b=d+sign*z/a,c=a+sign*r*v;
          if(!small.has(b)||!big.has(c)||w(a)+w(b)!==w(c)+w(d))continue;
          if((w(a)===w(c)&&w(b)===w(d))||(w(a)===w(d)&&w(b)===w(c)))continue;
          const key=[a,b,c,d].join(',');ensure(!recovered.has(key),'double enumeration');
          recovered.add(key);
        }
      }
    }
    ensure(oracle.size===recovered.size&&[...oracle].every(x=>recovered.has(x)),'hard owner mismatch');
    counts.ordered_physical_hard_collisions+=oracle.size;counts.exact_reconstructed+=recovered.size;
    counts.tagged_encodings++;data.cohorts++;data.collisions+=oracle.size;
   }
  }
  counts.schedules++;
 }
ensure(counts.ordered_physical_hard_collisions>0 && counts.schedules===15,'no positive cases');
console.log(JSON.stringify(counts));
