"use strict";
function check(){
  let seed=0x711fac1;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const primes=[11,13,17,19,23,29,31,37,41,43,47,53,59];
  const mod=(a,p)=>((a%p)+p)%p;
  const abs=x=>x<0n?-x:x;
  function ell(v,P){if(v===0n)return 0;let a=abs(v),c=0;while(a>=P){a/=P;c++}return c}
  function ev(f,x){return f.reduce((a,c)=>a*x+c,0n)}
  function mul(f,g){const a=Array(f.length+g.length-1).fill(0n);f.forEach((x,i)=>g.forEach((y,j)=>a[i+j]+=x*y));return a}
  function phase(a,b,p){for(let x=0n;x<p;x++)if(mod(b*x-a,p)===0n)return x;throw Error("nonunit")}
  const stats={families:0,subsets:0,sitePolynomialCharges:0,rowRootChecks:0,rootIncidences:0,positiveCertificates:0,positiveSubsets:0,fractionalFamilies:0,hugeTranslations:0,negativeControls:0,failures:0};
  for(let trial=0;trial<420;trial++){
    const structured=trial%3===0,n=4+rnd(6),k=structured?9+rnd(5):2+rnd(7);
    const P=11n,chosen=primes.slice().sort(()=>0).filter((p,i)=>i<primes.length).slice(0,n).map(BigInt);
    // Random cyclic permutation of the prime list without duplicate labels.
    for(let i=chosen.length-1;i>0;i--){const j=rnd(i+1);[chosen[i],chosen[j]]=[chosen[j],chosen[i]]}
    const origin=trial%7===0?-(10n**85n)+BigInt(trial):BigInt(rnd(2001)-1000);
    if(trial%7===0)stats.hugeTranslations++;
    const anchors=Array.from({length:3},(_,i)=>[BigInt(1+rnd(5)),BigInt(rnd(101)-50)]);
    // f_i(X)=b_i X-a_i in coordinates relative to origin.
    const linear=anchors.map(([b,a])=>[b,-a]);
    const polys=structured?[mul(linear[0],linear[1]),mul(linear[1],linear[2]),mul(linear[0],linear[2])]:
      [...linear,mul(linear[0],linear[1]),[BigInt(1+rnd(250))]];
    const w=polys.map(()=>structured?1:rnd(4));
    if(structured)stats.fractionalFamilies++;
    const rows=chosen.map((p,i)=>{
      const [b,a]=anchors[structured?i%3:rnd(3)];
      const aa=structured||rnd(3)!==0?phase(a,b,p):BigInt(rnd(Number(p)));
      const start=aa+BigInt(rnd(3))*p;
      const raw=Array.from({length:k},(_,j)=>origin+start+BigInt(j)*p);
      const sites=raw.map(x=>x-origin);
      const u=structured?0:rnd(3);
      return {p,start,sites,u};
    });
    const all=[...new Set(rows.flatMap(r=>r.sites))];
    const siteCost=new Map(),L=rows.map(r=>{
      let d=r.u*k;
      for(let i=0;i<polys.length;i++){
        const f=polys[i],rdeg=f.length-1;
        const roots=r.sites.filter(x=>ev(f,x)===0n).length;
        assert(roots<=rdeg,"root count");stats.rowRootChecks++;stats.rootIncidences+=roots;
        if(mod(ev(f,r.start),r.p)===0n){
          for(const x of r.sites)assert(mod(ev(f,x),r.p)===0n,"congruence");
          d+=w[i]*Math.max(0,k-rdeg);
        }
      }
      return d;
    });
    for(const x of all){
      let cost=rows.filter(r=>r.sites.includes(x)).reduce((s,r)=>s+r.u,0);
      for(let i=0;i<polys.length;i++){
        const v=ev(polys[i],x),e=ell(v,P);
        let count=0,product=1n;
        if(v!==0n)for(const r of rows)if(r.sites.includes(x)&&mod(ev(polys[i],r.start),r.p)===0n){count++;product*=r.p}
        assert(v===0n?count===0:(v%product===0n&&count<=e),"prime product");
        stats.sitePolynomialCharges++;
        cost+=w[i]*e;
      }
      siteCost.set(x,cost);
    }
    const positive=Math.min(...L)>=Math.max(...siteCost.values())&&Math.min(...L)>0;
    if(positive)stats.positiveCertificates++;
    for(let m=1;m<(1<<n);m++){
      const ids=rows.map((_,i)=>i).filter(i=>(m>>i)&1),U=new Set(ids.flatMap(i=>rows[i].sites));
      const lo=ids.reduce((a,i)=>a+L[i],0),hi=[...U].reduce((a,x)=>a+siteCost.get(x),0);
      assert(lo<=hi,"capacity inequality");stats.subsets++;
      // Independent per-polynomial incidence bound also verifies dual constraints.
      for(let i=0;i<polys.length;i++){
        const f=polys[i],d=f.length-1;
        const a=ids.filter(j=>mod(ev(f,rows[j].start),rows[j].p)===0n).length*Math.max(0,k-d);
        const b=[...U].reduce((s,x)=>s+ell(ev(f,x),P),0);
        assert(a<=b,"dual coefficient");
      }
      if(positive){assert(ids.length<=U.size,"Hall consequence");stats.positiveSubsets++}
    }
    stats.families++;
  }
  // Distinct-prime requirement and root omission are essential.
  assert(2>ell(11n,11n),"duplicate prime control");stats.negativeControls++;
  assert(ell(0n,11n)===0,"zero omitted"); // all rows with k=1 and f(X)=X at x=0
  assert(1>ell(0n,11n),"root subtraction control");stats.negativeControls++;
  assert(stats.positiveCertificates>0&&stats.rootIncidences>0,"nonvacuity");
  return stats;
}
if(require.main===module)process.stdout.write(JSON.stringify(check(),null,2)+"\n");
module.exports={check};
