// Test the two normal equations for arbitrary moving cubic factors.
function verifyMovingSummands() {
  let seed=196;const random=()=>((seed=seed*48271%2147483647)%7)-3;
  const gen=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const sum=x=>x.reduce((a,b)=>a+b,0),dot=(x,y)=>sum(x.map((v,i)=>v*y[i]));
  const plus=(...vv)=>vv[0].map((_,i)=>sum(vv.map(v=>v[i])));
  const scale=(a,v)=>v.map(x=>a*x);
  function tensor(n) {
    const dict=new Map();
    return gen(n,i=>gen(n,j=>gen(n,k=>{const key=[i,j,k].sort((a,b)=>a-b).join(',');
      if(!dict.has(key))dict.set(key,random());return dict.get(key)})));
  }
  const applied=(s,x,y)=>s.map(m=>dot(x,m.map(row=>dot(row,y))));
  let scalarChecks=0,vectorChecks=0,components=0;
  for(const [a,b] of [[1,2],[2,2],[2,3],[3,3],[4,2]])for(let count=0;count<12;count++) {
    const d=a+b,zero=n=>gen(n,()=>0), ca=tensor(a),cb=tensor(b);
    const ia=gen(d,()=>tensor(a)),ib=gen(d,()=>tensor(b));
    const motion=gen(d,()=>gen(a,()=>gen(b,random)));
    const left=x=>x.slice(0,a),right=x=>x.slice(a);
    const C=(x,y)=>[...applied(ca,left(x),left(y)),...applied(cb,right(x),right(y))];
    function rotation(v,x){const l=left(x),r=right(x);
      return [...gen(a,i=>-dot(v,motion.map(m=>dot(m[i],r)))),
              ...gen(b,j=>dot(v,motion.map(m=>dot(l,m.map(row=>row[j])))))];}
    function deriv(v,x,y) {
      const base=[...gen(a,i=>dot(v,ia.map(s=>applied(s,left(x),left(y))[i]))),
                  ...gen(b,i=>dot(v,ib.map(s=>applied(s,right(x),right(y))[i])))];
      return plus(base,rotation(v,C(x,y)),scale(-1,C(rotation(v,x),y)),scale(-1,C(x,rotation(v,y))));
    }
    const u=gen(a,random),n=gen(b,random),fullU=[...u,...zero(b)],fullN=[...zero(a),...n];
    const F=applied(ca,u,u),M=v=>scale(-1,left(rotation([...v,...zero(b)],fullN)));
    const D=(v,w)=>left(deriv(fullN,[...v,...zero(b)],[...w,...zero(b)]));
    function obstruction(x) {const f=C(x,x);
      return plus(scale(2,C(x,deriv(x,x,x))),scale(5,deriv(f,x,x)),scale(-4,deriv(x,x,f)));}
    const scalar=5*dot(M(F),F)-4*dot(applied(ca,M(u),u),F);
    if(dot(n,right(obstruction(fullU)))!==scalar)throw Error('normal scalar');
    scalarChecks++;
    const rhs=plus(applied(ca,u,D(u,u)),scale(-2,D(u,F)),scale(2,applied(ca,u,applied(ca,u,M(u)))),
                   scale(5,applied(ca,u,M(F))),scale(-2,applied(ca,M(u),F)));
    const evalAt=t=>left(obstruction(plus(fullU,scale(t,fullN))));
    const derivative12=plus(scale(8,evalAt(1)),scale(-8,evalAt(-1)),scale(-1,evalAt(2)),evalAt(-2));
    if(derivative12.some((v,i)=>v!==24*rhs[i]))throw Error('normal active vector');
    vectorChecks++;components+=a;
  }
  return {seed:196,scalarChecks,vectorChecks,vectorComponents:components,arithmetic:'exact integers'};
}

console.log(JSON.stringify(verifyMovingSummands(), null, 2));
