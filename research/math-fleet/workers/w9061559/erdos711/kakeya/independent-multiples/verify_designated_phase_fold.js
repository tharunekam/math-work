"use strict";
// Finite tests of the designated-residue fold on signed, separated APs.
const mod = (x,m) => ((x%m)+m)%m;
const add = (m,k,v=1) => m.set(k,(m.get(k)||0)+v);
const check = (value,label) => {if (!value) throw Error(label);};
function run() {
  const result = {scenarios:0,primeFolds:0,phaseClasses:0,markedPaths:0,nonzeroPhasePaths:0,
    newIntersectionPaths:0,nonprimaryLeftPaths:0,energyChecks:0,fibreChecks:0};
  for(const X of [90,128,180]) for(const variant of [0,1,2]) {
    ++result.scenarios;
    const L=36, primes=[2,3,5,7,11,13], rows=[], at=new Map(), pairs=new Map();
    const phaseSets=new Map(primes.map(p=>[p,new Set()]));
    for(let d=Math.floor(X/2)+1;d<=X;d++) {
      const p=primes.filter(p=>d%p===0).pop(); if (!p) continue;
      const a=mod(Math.floor(d/p)+variant,p<3?2:3);
      const cluster=variant===0?0:variant===1?1-2*(d%2):1-(d%3);
      const anchor=cluster*116711601120+37*variant;
      const start=d*(Math.floor((anchor-a)/d)-L/2)+a;
      const sites=Array.from({length:L},(_,i)=>start+i*d);
      phaseSets.get(p).add(mod(start,p));
      const row={d,p,a:mod(start,p),start,sites}; rows.push(row);
      for(const u of sites) {
        if (!at.has(u)) at.set(u,[]); at.get(u).push(row);
        for(const w of sites) if(u!==w) add(pairs,[u,w].join(","));
      }
    }
    for(const p of primes.filter(p=>phaseSets.get(p).size)) {
      ++result.primeFolds;
      const M=p*Math.ceil((X*L+1)/p), folded=new Map(), deg=new Map(), R=new Map();
      for(const row of rows) {
        const start=mod(row.start,M), shift=start-row.start;
        folded.set(row.d,{start,shift});
        for(const u of row.sites) {
          for(const j of [-1,0,1]) {
            const z=u+shift+j*M;
            if(0<=z&&z<2*M) add(deg,z);
          }
          for(const w of row.sites) if(u!==w) add(R,[u+shift,w+shift].join(","));
        }
      }
      for(const a of phaseSets.get(p)) {
        ++result.phaseClasses;
        const V=[...deg].filter(([z,h])=>h>=2 && mod(z,p)===a).map(([z])=>z);
        let energy=0;
        for(const d of rows.filter(d=>d.d%p===0)) {
          const counts=new Map();
          for(const z of V) add(counts,mod(z,d.d));
          let e=0;
          for(const n of counts.values()) e+=n*n;
          energy+=e;
          if(d.p!==p||d.a!==a) continue;
          for(const j of [-1,0,1]) {
            const leftStart=folded.get(d.d).start+j*M;
            let n=0;
            for(const [b,size] of counts) n+=size*(counts.get(mod(2*b-leftStart,d.d))||0);
            check(mod(leftStart,p)===a&&BigInt(n)**2n<=2n*BigInt(e)**2n,"phase Cauchy");
            ++result.energyChecks;
          }
        }
        const fibres=[new Map(),new Map(),new Map()];
        for(const e of rows.filter(e=>e.p===p&&e.a===a)) for(let i=0;i<L;i++) {
          const u=e.sites[i], partners=at.get(u).filter(d=>d!==e&&d.p===p&&d.a===a);
          if(!partners.length) continue;
          const shift=folded.get(e.d).shift;
          for(let j=i%2;j<L;j+=2) {
            if(j===i)continue;
            const w=e.sites[j],x=e.sites[(i+j)/2];
            if(at.get(w).length<2||at.get(x).length<2)continue;
            const v=u+shift,z=x+shift,y=w+shift;
            check([v,z,y].every(site=>deg.get(site)>=2&&mod(site,p)===a),"marked degree");
            const actual=pairs.get([u,w].join(","));
            for(const d of partners) {
              const dShift=folded.get(d.d).shift;
              const leftCopy=(v-u-dShift)/M;
              check([-1,0,1].includes(leftCopy),"left copy");
              if(leftCopy!==0)++result.nonprimaryLeftPaths;
              const found=d.sites.filter(site=>mod(site-(2*z-y),M)===0);
              check(found.length===1&&found[0]===u&&found[0]+y-(2*z-y)===w,"anchored recovery");
              if(R.get([v,y].join(","))>actual)++result.newIntersectionPaths;
              ++result.markedPaths; if(a!==0)++result.nonzeroPhasePaths;
              for(const B of [1,2,3]) if(actual<=B) add(fibres[B-1],[d.d,z,y].join(","));
            }
          }
        }
        for(const B of [1,2,3]) {
          let kept=0;
          for(const n of fibres[B-1].values()) {
            check(n<=B,"multiplicity uses original pair only"); ++result.fibreChecks; kept+=n;
          }
          check(BigInt(kept)**2n<=18n*BigInt(B*energy)**2n,"three-copy endpoint energy");
        }
      }
    }
  }
  check(result.nonzeroPhasePaths&&result.nonprimaryLeftPaths&&result.newIntersectionPaths,"phase coverage");
  return result;
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
