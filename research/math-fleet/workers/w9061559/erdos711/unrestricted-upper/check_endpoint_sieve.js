"use strict";
function audit(){
  "use strict";
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const mod=(a,b)=>((a%b)+b)%b;
  const floor=(a,b)=>(a-mod(a,b))/b;
  const check=(b,s)=>{if(!b)throw Error(s)};
  let sieveCases=0,diagonalTerms=0,lcmTerms=0,progressions=0,integers=0,majorized=0,controls=0;
  const primes=[2n,3n,5n,7n,11n,13n,17n,19n];
  for(const P of [primes,primes.slice(2),primes.slice(4),[3n,11n,19n],[]]){
    for(const R of [1n,5n,11n,23n,41n,90n,180n]){
      const all=[{d:1n,phi:1n,mu:1n}];
      for(const p of P)for(const a of all.slice())all.push({d:a.d*p,phi:a.phi*(p-1n),mu:-a.mu});
      const A=all.filter(a=>a.d<=R);
      const C=A.reduce((a,b)=>lcm(a,b.phi),1n),G=A.reduce((a,b)=>a+C/b.phi,0n);
      const byD=new Map(all.map(a=>[a.d,a]));
      const N=new Map(A.map(a=>[a.d,a.d*A.filter(r=>r.d%a.d===0n).reduce((s,r)=>s+byD.get(r.d/a.d).mu*r.mu*(C/r.phi),0n)]));
      check(N.get(1n)===G,"normalization");
      for(const a of A)check((N.get(a.d)<0n?-N.get(a.d):N.get(a.d))<=a.d*G,"weight bound");
      let diagonal=0n;
      for(const r of A){let y=0n;for(const d of A)if(d.d%r.d===0n)y+=N.get(d.d)/d.d;
        check(y===r.mu*C/r.phi,"Möbius inversion");diagonal+=r.phi*y*y;diagonalTerms++}
      check(diagonal===C*G,"diagonal quadratic");
      const product=P.reduce((a,b)=>a*b,1n);let raw=0n;
      for(const d of A)for(const e of A){raw+=N.get(d.d)*N.get(e.d)*(product/lcm(d.d,e.d));lcmTerms++}
      check(raw===product*C*G,"direct lcm quadratic");
      for(const start of [-31n,0n,29n,10n**35n+17n])for(const step of [1n,23n,29n]){
        let total=0n,count=0n;
        for(let j=0n;j<61n;j++){
          const x=start+j*step;let v=0n;
          for(const d of A)if(x%d.d===0n)v+=N.get(d.d);
          total+=v*v;integers++;
          if(P.every(p=>x%p!==0n)){check(v===G,"sieve majorant");count++;majorized++}
        }
        check(total>=count*G*G,"nonnegative majorant");
        progressions++;
      }
      try{check(N.get(1n)+1n===G,"mutated normalization")}catch(e){controls++}
      sieveCases++;
    }
  }
  let families=0,incidences=0,groupChecks=0,denseGroups=0,paths=0,fibreChecks=0,energyChecks=0,largeOffsets=0;
  for(const X of [60,100,180])for(const L of [6,10,14])for(const start of [-4000n,-1n,0n,25200n,10n**35n+19n]){
    const labels=[3n,5n,7n,11n,13n], D=[];
    for(let e=BigInt(Math.floor(X/2)+1);e<=BigInt(X);e++){
      const p=labels.find(p=>e%p===0n);if(p!==undefined)D.push({e,p,row:Array.from({length:L},(_,j)=>e*(floor(start,e)+1n+BigInt(j)))});
    }
    if(start>10n**30n)largeOffsets++;
    const site=new Map(), rowSets=new Map();
    for(const d of D){rowSets.set(d.e,new Set(d.row));for(const u of d.row){if(!site.has(u))site.set(u,[]);site.get(u).push(d);incidences++}}
    const V=new Set([...site].filter(([u,g])=>g.length>=2).map(([u])=>u));
    const fibres=new Map();
    for(const u of V){
      const group=site.get(u),h=group.length, buckets=new Map();
      for(const d of group){if(!buckets.has(d.p))buckets.set(d.p,[]);buckets.get(d.p).push(d)}
      const T=labels.filter(p=>u%p===0n).length;check(buckets.size<=T,"support bound");
      const large=[...buckets.values()].filter(g=>2*T*g.length>=h);
      check(2*large.reduce((s,g)=>s+g.length,0)>=h,"large group count");groupChecks++;
      if(h>=4*T)for(const g of large){check(4*T*(g.length-1)>=h,"partner count");denseGroups++}
      for(const g of large)for(const e of g){
        const i=e.row.indexOf(u);
        for(let j=i%2;j<L;j+=2)if(j!==i){
          const w=e.row[j],x=(u+w)/2n;if(!V.has(w)||!V.has(x))continue;
          for(const d of g)if(d.e!==e.e){
            check(x%e.p===0n&&w%e.p===0n&&d.e%e.p===0n&&mod(w-2n*x,d.e)===0n,"marked path");
            const key=[e.p,d.e,x,w].join(",");
            const a=fibres.get(key)||{u,w,n:0};a.n++;fibres.set(key,a);paths++;
          }
        }
      }
    }
    for(const a of fibres.values()){check(a.n<=D.filter(d=>rowSets.get(d.e).has(a.u)&&rowSets.get(d.e).has(a.w)).length,"actual fibre");fibreChecks++}
    for(const p of labels)for(const d of D.filter(d=>d.e%p===0n)){
      const C=new Map();for(const u of V)if(u%p===0n){const b=mod(u,d.e);C.set(b,(C.get(b)||0n)+1n)}
      let E=0n,J=0n;for(const [b,c] of C){E+=c*c;J+=c*(C.get(mod(2n*b,d.e))||0n)}
      check(J*J<=2n*E*E,"doubling fibre energy");energyChecks++;
    }
    families++;
  }
  check(paths>0&&denseGroups>0&&controls===sieveCases,"nonvacuous controls");
  return {sieveCases,diagonalTerms,lcmTerms,progressions,integers,majorized,negativeNormalizationControls:controls,families,incidences,groupChecks,denseGroups,paths,fibreChecks,energyChecks,largeOffsets};
}
console.log(JSON.stringify(audit(),null,2));
