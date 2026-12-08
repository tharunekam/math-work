// A finite realization using the first prime in each required octave.
function prime(n) {
  if (n<2) return false;
  for(let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
}
function nextPrime(n) { while(!prime(n)) n++; return n; }
function distinctFactors(n) {
  const f=[];
  for(let d=2;d*d<=n;d++) if(n%d===0) {
    f.push(d); while(n%d===0) n/=d;
  }
  if(n>1) f.push(n); return f;
}
function powmod(b,n,p) {
  let t=1;
  for(;n;n=Math.floor(n/2),b=(b*b)%p) if(n%2) t=(t*b)%p;
  return t;
}
function exponents(p) {
  const factors=distinctFactors(p-1);
  let g=2; while(factors.some(d=>powmod(g,(p-1)/d,p)===1)) g++;
  const e=Array(p);
  let v=powmod(g,p+1,p);
  for(let j=p+1;j<2*p;j++) { e[v]=j; v=v*g%p; }
  if(e.slice(1).includes(undefined)) throw Error("incomplete logarithms");
  return {g,e};
}
function sqrt(n) {
  if(n<2n) return n;
  let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) { const u=(t+n/t)/2n; if(u>=t) return t; t=u; }
}
function audit() {
  const qs=[],logs=[],labels=[0],mass=[1n],threshold=[1n],oldPlace=[1n],newPlace=[1n];
  for(let j=0;j<13;j++) {
    const q=nextPrime(2**(j+1)+1), big=BigInt(q);
    qs.push(q); logs.push(exponents(q));
    mass.push(mass[j]*big);
    const V=BigInt(mass[j+1].toString(2).length-1);
    const width=BigInt((j+2).toString(2).length);
    const bits=Number(sqrt(2n*V*V)-V-width);
    labels.push(Math.max(0,bits)); threshold.push(2n**BigInt(Math.max(0,bits)));
    oldPlace.push(oldPlace[j]*4n*big);
    newPlace.push(newPlace[j]*2n*big*((((j+1)&j)===0)?2n:1n));
  }
  const words=[];
  let activeModulusTooLarge=0;
  for(let p=29;p<=8192;p++) if(prime(p)) {
    const h=threshold.findIndex(t=>BigInt(p)<=t);
    if(h<=0) throw Error("missing height");
    if(qs[h-1]>=p) {activeModulusTooLarge++;continue;}
    let old=0n,word=0n;
    const digit=[];
    for(let j=0;j<h;j++) {
      const q=qs[j],e=logs[j].e[p%q];
      if(!(q<e&&e<2*q)) throw Error("digit bound");
      const marker=((j+1)&j)===0;
      const bit=marker?((h-1)>>Math.floor(Math.log2(j+1)))&1:0;
      digit.push(e-q);
      old+=BigInt(e)*oldPlace[j];word+=BigInt(e-q+2*q*bit)*newPlace[j];
    }
    if(word<newPlace[h-1]||2n*word>=newPlace[h]) throw Error("height envelope");
    words.push({p,h,old,word,digit});
  }
  const oldToNew=new Map(),newToOld=new Map(),owner=new Map(),removed=new Set();
  const counts={}; let pairs=0,collidingPairs=0,energy=0,decodedColumns=0,carryingPairs=0;
  const tagMass=threshold.map((_,h)=>{
    let z=0n;
    for(let j=0;j<h;j++)if(((j+1)&j)===0) z+=newPlace[j]*BigInt(2*qs[j]*(((h-1)>>Math.log2(j+1))&1));
    return z;
  });
  for(let i=0;i<words.length;i++) {
    const a=words[i];counts[a.h]=(counts[a.h]||0)+1;
    for(let j=0;j<=i;j++) {
      const b=words[j],u=a.old+b.old,v=a.word+b.word,h=Math.max(a.h,b.h);
      if(!(newPlace[h-1]<=v&&v<newPlace[h])) throw Error("pair height");
      let remainder=v-tagMass[h], other=1, rawCarry=0, anyCarry=false;
      for(let t=0;t<h;t++) {
        const marker=((t+1)&t)===0, q=qs[t], radix=(marker?4:2)*q;
        const digit=Number(remainder%BigInt(radix)); remainder/=BigInt(radix);
        const raw=(a.digit[t]||0)+(b.digit[t]||0), bitIndex=Math.log2(t+1);
        if(digit%(2*q)!==raw) throw Error("decoded payload");
        if(marker) other+=Math.floor(digit/(2*q))*2**bitIndex;
        const flags=marker?(((a.h-1)>>bitIndex)&1)+(((b.h-1)>>bitIndex)&1):0;
        rawCarry=Math.floor((raw+2*q*flags+rawCarry)/radix);
        if(rawCarry) anyCarry=true; decodedColumns++;
      }
      if(remainder||other!==Math.min(a.h,b.h)) throw Error("decoded smaller height");
      if(anyCarry) carryingPairs++;
      if((newToOld.has(v)&&newToOld.get(v)!==u)||(oldToNew.has(u)&&oldToNew.get(u)!==v))
        throw Error("collision transfer");
      oldToNew.set(u,v);newToOld.set(v,u);
      const key=v, weight=i===j?1:2;
      if(owner.has(key)) {
        const r=owner.get(key);collidingPairs++;
        for(const previous of r.indices) {
          const pair=[words[previous[0]],words[previous[1]]];
          // Mark each maximal-height endpoint in all colliding pairs.
          for(const t of pair) if(t.h===h) removed.add(t.p);
        }
        for(const t of [a,b]) if(t.h===h) removed.add(t.p);
        energy+=2*r.weight*weight+weight*weight;r.weight+=weight;r.indices.push([i,j]);
      } else {owner.set(key,{indices:[[i,j]],weight});energy+=weight*weight;}
      pairs++;
    }
  }
  const seen=new Set(),survivors=words.filter(x=>!removed.has(x.p));
  for(let i=0;i<survivors.length;i++) for(let j=0;j<=i;j++) {
    const sum=survivors[i].word+survivors[j].word;
    if(seen.has(sum)) throw Error("survivor Sidon failure");
    seen.add(sum);
  }
  return {prime_interval:[29,8192],prime_moduli:qs,primitive_roots:logs.map(x=>x.g),
    label_bits:labels,counts_by_height:counts,prime_words:words.length,active_modulus_too_large:activeModulusTooLarge,
    original_and_binary_pairs:pairs,decoded_payload_columns:decodedColumns,pairs_with_internal_carry:carryingPairs,distinct_sums:owner.size,repeated_unordered_pairs:collidingPairs,
    ordered_additive_energy:energy,discarded:removed.size,surviving_labels:survivors.length,distinct_survivor_sums:seen.size};
}
console.log(JSON.stringify(audit(),null,2));
