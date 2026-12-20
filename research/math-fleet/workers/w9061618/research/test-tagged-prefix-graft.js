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

function sidon(xs){
 const sums=new Set();for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++){
  const k=xs[i]+xs[j];if(sums.has(k))return false;sums.add(k);}
 return true;
}
function sumFree(ws){const v=new Set(ws);return ws.every(x=>ws.every(y=>!v.has(x+y)));}
function graft(A,words,digits,B,tot){
 ensure(sidon(A)&&A.every(a=>0<=a&&a<B),'bad prefix');
 ensure(sumFree(words)&&words.every(w=>w>0)&&new Set(words).size===words.length,'bad raw family');
 ensure(digits.every(d=>0<=d&&d<B),'bad digit');
 const fresh=words.map((w,i)=>2*B*w+digits[i]);if(!sidon(fresh))return;
 const joint=A.concat(fresh);ensure(sidon(joint),'mixed collision');
 tot.grafts++;tot.prefix_points+=A.length;tot.new_points+=fresh.length;
 tot.pair_sums+=joint.length*(joint.length+1)/2;tot.mixed_sums+=A.length*fresh.length;
}
const tiny={grafts:0,prefix_points:0,new_points:0,pair_sums:0,mixed_sums:0};
for(let B=2;B<=5;B++){
 const old=[];
 for(let mask=0;mask<1<<B;mask++){
  const xs=Array.from({length:B},(_,i)=>i).filter(i=>mask&1<<i);if(sidon(xs))old.push(xs);
 }
 for(let a=1;a<=6;a++)for(let b=a+1;b<=7;b++)for(let c=b+1;c<=8;c++){
  const ws=[a,b,c];if(!sumFree(ws))continue;
  for(let x=0;x<B;x++)for(let y=0;y<B;y++)for(let z=0;z<B;z++)for(const A of old)graft(A,ws,[x,y,z],B,tiny);
 }
}
const physical={grafts:0,prefix_points:0,new_points:0,pair_sums:0,mixed_sums:0},witnesses=[];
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
   const B=P-1,log=digitMap(P),old=Array.from({length:B},(_,p)=>p);
   const prefix=[];for(const p of old)if(sidon([...prefix,p]))prefix.push(p);
   const raw=[],digits=[],zs=[],seen=new Set();
   for(const [p,w] of words){
    if(p===P||seen.has(w))continue;
    const v=log.get(p%P)-(P+1),packed=2*B*w+v;
    ensure(mod[0]<w%(4*mod[0]) && w%(4*mod[0])<2*mod[0],'lowest digit range');
    if(!sidon([...zs,packed]))continue;
    raw.push(w);digits.push(v);zs.push(packed);seen.add(w);
   }
   graft(prefix,raw,digits,B,physical);
   if(witnesses.length<4)witnesses.push({mod,P,prefix,fresh:zs.length});
  }
 }
ensure(!sidon([0,4,8]),'expected non-sum-free obstruction');
ensure(!sidon([0,1,6,7]),'expected non-injective obstruction');
console.log(JSON.stringify({tiny,physical,witnesses}));
