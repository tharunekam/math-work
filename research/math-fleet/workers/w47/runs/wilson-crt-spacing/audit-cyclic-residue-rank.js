// Exact certificates for the Wilson ordered-residue bound.
// Rows and columns use ordinary residues mod the squarefree product.
function relations(ps) {
  const B=ps.reduce((a,b)=>a*b,1), phi=ps.reduce((a,b)=>a*(b-1),1);
  const entry=(x,y)=>{
    const diff=(y-x+B)%B; let sign=1;
    for(const p of ps) {
      const r=diff%p;
      if(r>1) return 0;
      if(r===1) sign=-sign;
    }
    return sign;
  };
  return {B,phi,entry};
}
function inverseMod(a) {
  const prime=65521;
  let k=prime-2,base=a,value=1;
  while(k){if(k%2) value=value*base%prime;base=base*base%prime;k=Math.floor(k/2);}
  return value;
}
function rank(ps) {
  const {B,phi,entry}=relations(ps), mod=65521;
  const m=Array.from({length:B},(_,i)=>Int32Array.from({length:B},(_,j)=>(entry(i,j)+mod)%mod));
  let pivots=0;
  for(let j=0;j<B;++j) {
    let i=pivots;
    while(i<B && !m[i][j]) ++i;
    if(i===B) continue;
    [m[i],m[pivots]]=[m[pivots],m[i]];
    const pivot=m[pivots],inv=inverseMod(pivot[j]);
    for(let y=pivots+1;y<B;++y) {
      if(!m[y][j]) continue;
      const row=m[y],scale=row[j]*inv%mod;
      for(let t=j;t<B;++t) row[t]=((row[t]-scale*pivot[t])%mod+mod)%mod;
    }
    ++pivots;
  }
  if(pivots!==phi) throw Error("matrix rank");
  const digits=x=>ps.reduce((s,p)=>s+x%p,0);
  const sharp=Array.from({length:B},(_,i)=>i).filter(x=>ps.every(p=>x%p!==p-1))
    .sort((a,b)=>digits(b)-digits(a)||a-b);
  if(sharp.length!==phi || sharp.some((x,i)=>sharp.slice(i+1).some(y=>entry(x,y)))) throw Error("sharp order");
  // The principal minor on sharp has diagonal one, every entry above it zero.
  // Thus it has determinant exactly one over the integers, independent of mod.
  return {primes:ps,modulus:B,phi,rankMod65521:pivots,unitTriangularMinor:sharp};
}
function exactMaximum(ps) {
  const {B,phi,entry}=relations(ps),end=2**B;
  const incoming=Array.from({length:B},(_,v)=>Array.from({length:B},(_,u)=>
    u!==v&&entry(u,v)?2**u:0).reduce((a,b)=>a+b,0));
  const ok=new Uint8Array(end),card=new Uint8Array(end);ok[0]=1;
  let max=0,feasible=0;
  for(let mask=1;mask<end;++mask) {
    card[mask]=card[mask&(mask-1)]+1;
    for(let remaining=mask;remaining;remaining&=remaining-1) {
      const bit=remaining&-remaining,i=31-Math.clz32(bit),rest=mask-bit;
      if(ok[rest] && !(incoming[i]&rest)) { ok[mask]=1;break; }
    }
    if(ok[mask]) { ++feasible;max=Math.max(max,card[mask]);}
  }
  if(max!==phi) throw Error("exhaustive forbidden-order maximum");
  return {primes:ps,modulus:B,subsets:end,admissibleNonemptySubsets:feasible,maximum:max};
}
function run() {
  const lists=[[2],[3],[5],[7],[2,3],[2,5],[2,7],[3,5],[3,7],[2,3,5],[2,3,7],[2,5,7],[3,5,7],[2,3,5,7]];
  const matrices=lists.map(rank),subsets=lists.filter(ps=>relations(ps).B<=21).map(exactMaximum);
  const coefficient=(n,ps)=>{const {B,phi}=relations(ps);return B*Math.floor((n-ps.length)/phi);};
  const recordCoefficients=[24,25,26,27,32,50,100,250,1000].map(n=>({n,
    two:coefficient(n,[2]),six:coefficient(n,[2,3]),thirty:coefficient(n,[2,3,5]),twoHundredTen:coefficient(n,[2,3,5,7])}));
  return {matrices,exhaustiveOrders:subsets,recordCoefficients};
}

console.log(JSON.stringify(run(),null,2));
