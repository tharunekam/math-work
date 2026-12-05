function primeTables(p,d) {
  const size=p**d;
  for(let code=1;code<size;code++) {
    if(code%p===0) continue;
    let tmp=code; const f=[];
    for(let k=0;k<d;k++){f.push(tmp%p);tmp=Math.floor(tmp/p);}
    let x=1; const seq=[];
    do {
      seq.push(x);
      const top=Math.floor(x/p**(d-1)); let v=0,old=x;
      for(let k=0;k<d;k++) {
        const prev=k===0?0:old%p;
        if(k>0) old=Math.floor(old/p);
        v+=((prev-top*f[k])%p+p)%p*p**k;
      }
      x=v;
    } while(x!==1);
    if(seq.length===size-1) return [seq,new Map(seq.map((x,i)=>[x,i]))];
  }
  throw Error('primitive polynomial');
}
function verify(p,s) {
  const q=p**s, d=4*s, [exp,log]=primeTables(p,d), ord=q**4-1, mod=ord/(q-1);
  const check=(v)=>{if(!v) throw Error('projective pencil q='+q);};
  function add(x,y) {
    if(p===2) return x^y;
    let z=0;
    for(let j=0;j<d;j++) { z+=((x%p+y%p)%p)*p**j;x=Math.floor(x/p);y=Math.floor(y/p);}
    return z;
  }
  const mul=(x,y)=>!x||!y?0:exp[(log.get(x)+log.get(y))%ord];
  const base=[0,...Array.from({length:q-1},(_,i)=>exp[mod*i])], theta=exp[1];
  const row=[0,...base.map(x=>log.get(add(theta,x))%mod)], sites=new Set(), diffs=new Set();
  for(const x of row) for(const y of row) {sites.add((x+y)%mod);diffs.add((x-y+mod)%mod);}
  check(row.length===q+1 && sites.size===(q+1)*(q+2)/2);
  const counts=new Int32Array(mod);
  for(const x of sites) for(const y of sites) counts[(x-y+mod)%mod]++;
  const plane=new Map();
  function push(v) {
    const raw=add(add(v[0],mul(theta,v[1])),mul(exp[2],v[2]));
    plane.set(log.get(raw)%mod,{raw,v});
  }
  push([1,0,0]); for(const a of base) push([a,1,0]);
  for(const a of base) for(const b of base) push([a,b,1]);
  check(plane.size===q*q+q+1);
  const specials=new Set();
  if(p===2) for(const e of plane.keys()) if(e&&plane.has((e+2)%mod)) {
    specials.add((mod-e)%mod); specials.add(e);
  }
  if(p===2) check(specials.size===2*q);
  let twists=0, generic=0;
  const residue=(x)=>(x%p+p)%p;
  const D=(P,Q)=>[residue(P[1]*P[1]-4*P[0]*P[2]),
    residue(2*P[1]*Q[1]-4*(P[0]*Q[2]+P[2]*Q[0])),
    residue(Q[1]*Q[1]-4*Q[0]*Q[2])];
  for(let h=0;h<mod;h++) {
    const r=counts[h];
    if(!h){check(r===sites.size);continue;}
    if(diffs.has(h)){check(r===q+1);continue;}
    if(specials.has(h)){check(r===(q+2)/2);continue;}
    if(p!==2) {
      const ps=[],qs=[];
      for(const [e,Q] of plane) {
        const P=plane.get((e+h)%mod);if(!P)continue;
        const ratio=exp[(h+log.get(Q.raw)-log.get(P.raw)+ord)%ord];
        check(ratio>0&&ratio<p);
        ps.push(P.v.map(x=>x*ratio%p));qs.push(Q.v);
        if(ps.length===2) break;
      }
      const u=D(...ps),v=D(...qs);
      const same=[[0,1],[1,2],[2,0]].every(([i,j])=>residue(u[i]*v[j]-u[j]*v[i])===0);
      if(same) {check(r<=2);twists++;continue;}
    }
    check(r<=2 || Math.max(0,Math.abs(4*r-q)-14)**2<=4*q);
    generic++;
  }
  return [q,mod,twists,specials.size,generic];
}
const results=[[3,1],[5,1],[7,1],[11,1],[13,1],[2,1],[2,2],[2,3],[2,4]].map(([p,s])=>verify(p,s));

console.log("q, shifts, detected odd twists, inseparable shifts, remaining off-ratio shifts");
for(const row of results) console.log(row.join(" "));
