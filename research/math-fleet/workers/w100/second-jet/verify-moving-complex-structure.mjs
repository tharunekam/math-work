function verifyMovingComplex() {
  const p=1009,mod=x=>(x%p+p)%p;
  let state=451,checks=0;
  const next=()=>((state=state*48271%2147483647)%p);
  const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const sum=xs=>mod(xs.reduce((a,b)=>a+b,0)),dot=(v,w)=>sum(v.map((a,i)=>a*w[i]));
  const vm=(k,x)=>x.map(a=>mod(k*a)),va=(...xs)=>xs[0].map((_,i)=>sum(xs.map(v=>v[i])));
  const mv=(m,x)=>m.map(v=>dot(v,x));
  const match=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks++};
  for(const n of [2,3,4])for(let sample=0;sample<15;sample++) {
    function tensor(){const o={};return arr(n,i=>arr(n,j=>arr(n,k=>{let key=[i,j,k].sort((a,b)=>a-b).join(',');return o[key]??=next()})))}
    function skew(){const o={};return arr(n,i=>arr(n,j=>{if(i===j)return 0;const k=[Math.min(i,j),Math.max(i,j)].join(',');o[k]??=next();return i<j?o[k]:mod(-o[k])}))}
    const t=tensor(),bt=tensor(),u=arr(n,tensor),v=arr(n,tensor),bu=arr(n,tensor),bv=arr(n,tensor);
    const a=arr(n,skew),b=arr(n,skew),ba=arr(n,skew),bb=arr(n,skew);
    const ev=(s,x,y)=>s.map(m=>dot(x,mv(m,y)));
    const cubic=(s,q,x,y)=>arr(n,i=>dot(q,s.map(t=>ev(t,x,y)[i])));
    const motion=(s,d,x)=>arr(n,i=>dot(d,s.map(m=>dot(m[i],x))));
    const pos=(...xs)=>[va(...xs.map(v=>v[0])),va(...xs.map(v=>v[1]))];
    const times=(c,x)=>[vm(c,x[0]),vm(c,x[1])];
    const C=(x,y)=>[ev(bt,x[1],y[1]),ev(t,x[0],y[0])];
    const M=(d,x)=>[va(motion(a,d[0],x[1]),motion(b,d[1],x[1])),va(motion(ba,d[1],x[0]),motion(bb,d[0],x[0]))];
    const J=(d,x,y)=>pos([va(cubic(u,d[0],x[1],y[1]),cubic(v,d[1],x[1],y[1])),
          va(cubic(bu,d[1],x[0],y[0]),cubic(bv,d[0],x[0],y[0]))],
        M(d,C(x,y)),times(-1,C(M(d,x),y)),times(-1,C(x,M(d,y))));
    const z=arr(n,next),w=arr(n,next),x=[z,w],F=C(x,x),[f,h]=F,g=J(x,x,x);
    const raw=pos(times(2,C(x,g)),times(5,J(F,x,x)),times(-4,J(x,x,F)))[0];
    const c04=va(vm(5,cubic(u,f,w,w)),vm(6,ev(bt,w,motion(ba,w,f))));
    const c31=v0=>va(vm(2,ev(bt,v0,cubic(bv,z,z,z))),vm(-4,cubic(u,z,v0,h)),
                    vm(-10,ev(bt,v0,motion(ba,h,z))),vm(4,ev(bt,h,motion(ba,v0,z))));
    const c22=va(vm(2,ev(bt,w,cubic(bu,w,z,z))),vm(5,cubic(v,h,w,w)),vm(-4,cubic(v,w,w,h)),
          vm(-4,ev(bt,w,ev(t,z,motion(a,z,w)))),vm(5,motion(a,f,h)),vm(-4,motion(a,z,ev(t,z,f))));
    const c13=va(vm(6,ev(bt,w,motion(bb,z,f))),vm(-4,ev(bt,w,ev(t,z,motion(b,w,w)))),
          vm(-10,ev(bt,w,motion(bb,f,z))),vm(-4,motion(b,w,ev(t,z,f))));
    const c40=va(vm(5,motion(b,h,h)),vm(4,ev(bt,h,motion(bb,z,z))));
    match(raw,va(c04,c31(w),c22,c13,c40),'five original bidegrees');
    const q=arr(n,next);
    match(mod(dot(q,c31(w))-dot(w,c31(q))),
          mod(4*dot(h,va(ev(bt,q,motion(ba,w,z)),vm(-1,ev(bt,w,motion(ba,q,z)))))),
          'antisymmetric part of the (3,1) matrix');
    match(dot(h,c40),mod(4*dot(ev(bt,h,h),motion(bb,z,z))),'quartic-gradient syzygy');
  }
  // For the remaining binary repeated-root case fix h=x^2 y.
  for(let k=0;k<15;k++){
    const x=next(),y=next(),h=[mod(2*x*y),mod(x*x)];
    const ez=[mod(-y),x],eh=[mod(-h[1]),h[0]];
    const th=[mod(h[0]*ez[1]+h[1]*ez[0]),mod(h[0]*ez[0])];
    match(th,vm(-y,eh),'orthogonal repeated-root identity');
  }
  return {seed:451,prime:p,dimensions:[2,3,4],instances:45,exactComparisons:checks};
}

console.log(JSON.stringify(verifyMovingComplex(), null, 2));
