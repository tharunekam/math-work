// Complete order-nine regular polygon with five more planar sites.
// Exact arithmetic in Q(zeta_9), normalized projective coefficient vectors.
export function verify(){
 const t=9,F=[1,0,0,1,0,0,1],d=6;
 const abs=x=>x<0n?-x:x, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){let z=x%y;x=y;y=z}return x};
 function val(incoming=[],den=1n){
  let c=Array(Math.max(d,incoming.length)).fill(0n);incoming.forEach((x,i)=>c[i]=BigInt(x));
  for(let i=c.length-1;i>=d;i--){let b=c[i];for(let j=0;j<d;j++)c[i-d+j]-=BigInt(F[j])*b;}
  c=c.slice(0,d);if(den===0n)throw Error('zero denominator');
  let factor=c.reduce(gcd,abs(den));if(den<0n)factor=-factor;
  return {c:c.map(x=>x/factor),n:den/factor};
 }
 const key=x=>x.c.join(',')+'/'+x.n, eq=(x,y)=>key(x)===key(y);
 const plus=(x,y)=>val(x.c.map((v,i)=>v*y.n+y.c[i]*x.n),x.n*y.n);
 const minus=(x,y)=>val(x.c.map((v,i)=>v*y.n-y.c[i]*x.n),x.n*y.n);
 const mul=(x,y)=>{let c=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]+=x.c[i]*y.c[j];return val(c,x.n*y.n);};
 const z=val([0,1]),one=val([1]),zero=val(),Z=[one];for(let i=1;i<t;i++)Z.push(mul(Z[i-1],z));
 const aut=(x,g)=>x.c.reduce((p,c,i)=>plus(p,mul(val([c],x.n),Z[i*g%t])),zero);
 const cj=x=>aut(x,8),norm=x=>mul(x,cj(x)),dist=(x,y)=>norm(minus(x,y));
 const inv=x=>{let prod=one;for(let i=2;i<t;i++)if(gcd(BigInt(i),9n)===1n)prod=mul(prod,aut(x,i));const N=mul(x,prod);if(N.c.slice(1).some(x=>x!==0n))throw Error('nonrational norm');
   const y=mul(prod,val([N.n],N.c[0]));if(!eq(mul(x,y),one))throw Error('invalid inverse');return y;};
 const old=Z.slice(1,5).map(z=>dist(z,one)),oldSet=new Set(old.map(key));
 const candidates=new Map([[key(zero),zero]]);
 let triples=0,absolute=0;
 for(let b=1;b<t;b++)for(let c=b+1;c<t;c++){
  const A=minus(one,cj(Z[b])),B=minus(one,Z[b]),C=minus(one,cj(Z[c])),E=minus(one,Z[c]);
  const inverse=inv(minus(mul(A,E),mul(C,B)));
  for(const l of old)for(const j of old)for(const k of old){
   triples++;const s=minus(j,l),v=minus(k,l),x=mul(minus(mul(s,E),mul(v,B)),inverse);
   if(!eq(dist(x,one),l)||!eq(dist(x,Z[b]),j)||!eq(dist(x,Z[c]),k))continue;
   absolute++;if(eq(norm(x),one))continue;for(const u of Z){let y=mul(x,u);candidates.set(key(y),y)}
  }
 }
 const X=[],pals=[];for(const y of candidates.values()){
  const labels=new Set(oldSet);for(const u of Z)labels.add(key(dist(y,u)));
  if(labels.size<=7){X.push(y);pals.push(labels)}
 }
 const edges=X.map((p,i)=>X.map(q=>key(dist(p,q))));
 let max=0,largest=[],counts=[1],full=[];
 function extend(from,sel,labels){
  if(sel.length>max){max=sel.length;largest=sel.slice()}
  if(sel.length>=5){full.push({extras:sel.slice(),labels:[...labels]});return;}
  for(let i=from;i<X.length;i++){
   const p=new Set([...labels,...pals[i]]);for(const j of sel)p.add(edges[i][j]);if(p.size>7)continue;
   counts[sel.length+1]=(counts[sel.length+1]||0)+1;extend(i+1,[...sel,i],p)
  }
 }
 extend(0,[],oldSet);
 return {primitive_order:9,degree:6,normalized_triples:triples,three_equations_consistent:absolute,
    candidates_including_center:X.length,full_candidates:X.map((x,i)=>({value:key(x),radius:key(norm(x)),spoke_spectrum:[...pals[i]].sort()})),compatible_pairs:X.flatMap((x,i)=>X.flatMap((y,j)=>{if(i>=j)return [];const v=new Set([...pals[i],...pals[j],edges[i][j]]);return v.size<=7?[[i,j]]:[]})),extension_subset_counts:counts,maximum_extra_sites_observed:max,
    maximum_witness:largest.map(i=>key(X[i])),fourteen_site_extensions:full.length,examples:full.slice(0,2)};
}
if(typeof process!=='undefined' && process.argv[1]?.endsWith('verify_nonagon_extensions.mjs'))console.log(JSON.stringify(verify(),null,2));
