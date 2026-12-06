// Replay the coefficients in UniversalHolomorphicNormal.md with Node.js.
function verify() {
  // Primality and 1019 ≡ 3 mod 4 give the field F_1019[i].
  const prime = 1019;
  const inverseThree = 340;
  const mod = x => (x % prime + prime) % prime;
  const plus = (x,y) => [mod(x[0]+y[0]), mod(x[1]+y[1])];
  const mul = (x,y) => [mod(x[0]*y[0]-x[1]*y[1]),mod(x[0]*y[1]+x[1]*y[0])];
  const conj = x => [x[0],mod(-x[1])];
  const zero = () => [0,0];
  const sum = xs => xs.reduce(plus,zero());
  const dot = (x,y) => sum(x.map((a,i)=>mul(a,y[i])));
  const vadd = (...xs) => xs[0].map((_,i)=>sum(xs.map(x=>x[i])));
  const scale = (k,x) => x.map(a=>mul([k,0],a));
  const trans = m => m[0].map((_,j)=>m.map(row=>row[j]));
  const mv = (m,v) => m.map(row=>dot(row,v));
  const adj = m => trans(m).map(row=>row.map(conj));
  const lin = (s,z) => s.map(a=>a.map(row=>dot(row,z)));
  const ev = (s,z,v) => mv(lin(s,z),v);
  const symkey = (...a) => [...a].sort((x,y)=>x-y).join(',');
  let rng=35, assertions=0;
  const next = () => (rng=(rng*48271)%2147483647)%37-18;
  const scalar = () => [next(),next()];
  function same(a,b,label) {
    if(JSON.stringify(a)!==JSON.stringify(b)) throw Error(label);
    ++assertions;
  }
  for(const n of [1,2,3,4,5]) {
    const arr = f => Array.from({length:n},(_,i)=>f(i));
    for(let sample=0;sample<19;sample++){
      const tm={},um={};
      const t=arr(i=>arr(j=>arr(k=>tm[symkey(i,j,k)]??=scalar())));
      const u=arr(i=>arr(j=>arr(k=>um[i+'|'+symkey(j,k)]??=scalar())));
      const bt=t.map(a=>a.map(row=>row.map(conj)));
      const a=arr(()=>arr(scalar)), at=trans(a), z=arr(scalar), w=z.map(conj), y=arr(scalar);
      const c=(v,q)=>ev(bt,v.map(conj),q.map(conj));
      const m=v=>mv(a,v.map(conj));
      const ux=lin(u,z), uz=(v,q)=>ev(u,v,q);
      const d=(v,q)=>vadd(uz(v,q),mv(adj(lin(u,v)),q),mv(adj(lin(u,q)),v));
      const f=c(z,z), g=d(z,z), mz=m(z), uz2=uz(z,z);
      // Directly evaluate the original five-term real vector equation.
      const active=vadd(c(z,g),scale(-2,d(z,f)),scale(2,c(z,c(z,mz))),scale(5,c(z,m(f))),scale(-2,c(mz,f)));
      // Independently group its coefficients by phase +3, -3, -1.
      const positive=scale(-2,vadd(mv(adj(lin(u,f)),z),c(mz,f)));
      const minusThree=vadd(c(z,uz2),scale(-2,mv(adj(ux),f)),scale(5,c(z,m(f))));
      const minusOne=scale(2,vadd(c(z,mv(adj(ux),z)),scale(-1,uz(z,f)),c(z,c(z,mz))));
      same(active,vadd(positive,minusThree,minusOne),'three frequencies');
      same(minusOne,scale(2,vadd(ev(bt,w,vadd(mv(trans(ux),w),ev(t,z,mv(a,w)))),scale(-1,mv(ux,ev(bt,w,w))))),'polarized mixed identity');
      // Insert the necessary mixed partner U = -(1/3) A^t T.
      const up=arr(i=>arr(j=>arr(k=>mul([-inverseThree,0],dot(at[i],arr(l=>t[l][j][k]))))));
      const upz=lin(up,z);
      const minusThreePartner=vadd(c(z,ev(up,z,z)),scale(-2,mv(adj(upz),f)),scale(5,c(z,m(f))));
      const combo=arr(i=>arr(j=>plus(mul([17,0],conj(a[i][j])),mul([-1,0],conj(at[i][j])))));
      same(scale(3,minusThreePartner),ev(bt,w,mv(combo,f)),'17A minus transpose');
      // Compare the transpose-symmetric part of the differentiated equation.
      const k=arr(i=>arr(j=>plus(a[i][j],mul([-1,0],at[i][j]))));
      const hz=ev(t,z,z), kh=mv(k,hz), tz=lin(t,z);
      const derivative=arr(j=>{const e=arr(i=>[+(i===j),0]);return vadd(ev(t,e,kh),scale(2,mv(tz,mv(k,mv(tz,e)))));});
      const dmat=trans(derivative);
      const sym=lin(t,kh);
      same(dmat.map((row,i)=>vadd(row,trans(dmat)[i])),sym.map(row=>scale(2,row)),'symmetric derivative isolates T(KH)');
      const r=ev(t,y,mv(a,w));
      same(dot(r,ev(bt,w,w)),dot(y,ev(t,mv(a,w),ev(bt,w,w))),'scalar frequency gradient transpose');
    }
  }
  return {field:'F1019[i] with coordinate conjugation',seed:35,dimensions:[1,2,3,4,5],instances:95,assertions};
}

console.log(JSON.stringify(verify(), null, 2));
