// Exact extension deck for a full polygon or a polygon with one missing site.
// Exact arithmetic in Q(zeta_9), normalized projective coefficient vectors.
export function verify(t,h,limit){
 const factors={9:[1,0,0,1,0,0,1],12:[1,0,-1,0,1]};
 const F=factors[t],d=F.length-1;
 if(h!==t&&h!==t-1)throw Error('this routine fixes at most one omitted grid vertex');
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
 const cj=x=>aut(x,t-1),norm=x=>mul(x,cj(x)),dist=(x,y)=>norm(minus(x,y));
 const inv=x=>{let prod=one;for(let i=2;i<t;i++)if(gcd(BigInt(i),BigInt(t))===1n)prod=mul(prod,aut(x,i));const N=mul(x,prod);if(N.c.slice(1).some(x=>x!==0n))throw Error('nonrational norm');
   const y=mul(prod,val([N.n],N.c[0]));if(!eq(mul(x,y),one))throw Error('invalid inverse');return y;};
 const old=Z.slice(1,1+Math.floor(t/2)).map(z=>dist(z,one)),oldSet=new Set(old.map(key));
 const candidates=new Map([[key(zero),zero]]);
 let triples=0,absolute=0;
 for(let b=1;b<t;b++)for(let c=b+1;c<t;c++){
  const A=minus(one,cj(Z[b])),B=minus(one,Z[b]),C=minus(one,cj(Z[c])),E=minus(one,Z[c]);
  const inverse=inv(minus(mul(A,E),mul(C,B)));
  for(const l of old)for(const j of old)for(const k of old){
   triples++;const s=minus(j,l),v=minus(k,l),x=mul(minus(mul(s,E),mul(v,B)),inverse);
   if(!eq(dist(x,one),l)||!eq(dist(x,Z[b]),j)||!eq(dist(x,Z[c]),k))continue;
   absolute++;for(const u of Z){let y=mul(x,u);candidates.set(key(y),y)}
  }
 }
 const core=Z.slice(0,h),coreSet=new Set(core.map(key)),X=[],pals=[],outside=[];
 for(const y of candidates.values()){
  if(coreSet.has(key(y)))continue;
  const labels=new Set(oldSet);for(const u of core)labels.add(key(dist(y,u)));
  if(labels.size<=limit){X.push(y);pals.push(labels);if(!eq(norm(y),one))outside.push(key(y));}
 }
 const edges=X.map(p=>X.map(q=>key(dist(p,q))));
 let max=0,largest=[],counts=[1];
 function extend(from,chosen,labels){
   if(chosen.length>max){max=chosen.length;largest=chosen.slice();}
   for(let i=from;i<X.length;i++){
     const v=new Set([...labels,...pals[i]]);for(const j of chosen)v.add(edges[i][j]);
     if(v.size>limit)continue;
     const n=chosen.length+1;counts[n]=(counts[n]??0)+1;extend(i+1,[...chosen,i],v);
   }
 }
 extend(0,[],oldSet);
 return {t,h,palette_limit:limit,normalized_triples:triples,consistent:absolute,
   individual_candidates:X.length,offcircle_candidates:outside.length,extras_by_size:counts,
   maximum_total:h+max,largest:largest.map(i=>key(X[i])),candidates:X.map((x,i)=>({coefficients:key(x),spokes:[...pals[i]].sort()}))};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('verify_near_full_spokes.mjs'))console.log(JSON.stringify([verify(9,8,6),verify(12,12,9)],null,2));
