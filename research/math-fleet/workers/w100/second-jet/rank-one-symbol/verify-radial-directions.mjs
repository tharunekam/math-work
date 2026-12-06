// Exact direct evaluations of the radial quartic obstruction. Run with Node.js.
"use strict";

function check(d, seed, radical) {
  const indexes = Array.from({ length: d }, (_, i) => i);
  const zero = () => indexes.map(() => 0n);
  const h = zero();
  h[0] = 1n;
  const key = a => a.slice().sort((i, j) => i - j).join(",");
  let state = seed;
  function random() {
    state = (state * 48271) % 2147483647;
    return BigInt(state % 7 - 3);
  }
  function cubic() { return new Map(); }
  const c = cubic();
  const j = indexes.map(cubic);
  for (const a of indexes) for (let b = a; b < d; b++) for (let k = b; k < d; k++) {
    c.set(key([a,b,k]), (radical ? a === 0 : b === 0) ? 0n : random());
  }
  for (const u of indexes) for (const a of indexes)
    for (let b = a; b < d; b++) for (let k = b; k < d; k++) {
      let coefficient = random();
      if (radical && a === 0) coefficient = -c.get(key([u,b,k]));
      if (!radical && b === 0) coefficient = -2n*c.get(key([0,u,k]));
      j[u].set(key([a,b,k]), coefficient);
    }
  const w = indexes.map(random);
  function add(...summands) { return indexes.map(i => summands.reduce((s,v) => s+v[i],0n)); }
  function scale(k,u) { return u.map(a => k*a); }
  function dot(u,v) { return u.reduce((s,a,i) => s+a*v[i],0n); }
  function bilinear(t,u,v) {
    return indexes.map(i => {
      let s = 0n;
      for (const a of indexes) for (const b of indexes) s += t.get(key([i,a,b]))*u[a]*v[b];
      return s;
    });
  }
  const C = (u,v) => bilinear(c,u,v);
  const J = (s,u,v) => add(...indexes.map(i => scale(s[i],bilinear(j[i],u,v))));
  function Q(v) {
    const f=C(v,v);
    return add(scale(2n,C(v,J(v,v,v))),scale(5n,J(f,v,v)),scale(-4n,J(v,v,f)));
  }
  const same = (a,b,tag) => { if (a.length!==b.length || a.some((x,i)=>x!==b[i])) throw Error(tag); };
  if (radical) {
    same([dot(h,Q(w))],[-dot(C(w,w),C(w,w))],"fully differentiated radial condition");
    return 1;
  }
  const y=C(h,w), t=J(h,h,w);
  const vals=[-2n,-1n,0n,1n,2n].map(s => Q(add(h,scale(s,w))));
  const combination = coeffs => add(...coeffs.map((k,i)=>scale(k,vals[i])));
  same(combination([1n,-8n,0n,8n,-1n]),
    scale(12n, add(scale(4n,C(h,t)),scale(-8n,J(h,h,y)),scale(-24n,C(h,y)))),
    "linear coefficient");
  same([dot(h,combination([-1n,16n,-30n,16n,-1n]))],
    [24n*(-4n*dot(t,y)-28n*dot(y,y))],"quadratic radial coefficient");
  return 2;
}
let count=0;
for (let d=2;d<=5;d++) for (let seed=1;seed<=16;seed++) {
  count+=check(d,seed,false)+check(d,seed,true);
}
console.log(JSON.stringify({checked:count, dimensions:[2,3,4,5],arithmetic:"BigInt",status:"pass"}));
