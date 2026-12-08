"use strict";

function verifyActualPhaseMass() {
  const mod = (x, p) => (x % p + p) % p;
  const primes = [[1021, 64, 191, 12, 43], [2053, 80, 251, 18, 61], [4093, 112, 337, 24, 83]];
  const counts = { trees: 0, sites: 0, stoppedOuter: 0, stoppedInner: 0, leaf: 0, signedCells: 0, clippedLeafSites: 0, correlationBlocks: 0, nonzeroBlocks: 0, comparedCoefficients: 0, triangleChecks: 0 };
  let seed = 20261208;
  function rnd(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed % n;
  }
  function check(ok, detail) { if (!ok) throw new Error(detail); }

  function sumSignal(map, x, z, t, sign, p0, p1, p2, select, M, reds) {
    const value = ((x*x + 7*x + 3) % 11 < 5 ? M : 0) - reds;
    const u0=mod(mod(x*x,p0)*mod(x*x+3,p0)+5*x+7,p0);
    const u1=mod(mod(z*z,p1)*z+2*z+3,p1), u2=mod(t*t+5*t+7,p2);
    const imag0=select%2, imag1=(select>>1)%2;
    for(const a of [-1,1]) for(const b of [-1,1]) {
      // 2 Re(e)=e+e^-1 and 2 Im(e)=-i(e-e^-1).
      const rotate=(4-imag0-imag1)%4;
      const coeff=value*sign*(imag0?a:1)*(imag1?b:1);
      const key=[mod(a*u0,p0),mod(b*u1,p1),u2].join(",");
      const [re,im]=map.get(key)||[0,0];
      const next=[re+[1,0,-1,0][rotate]*coeff, im+[0,1,0,-1][rotate]*coeff];
      if(next[0]===0&&next[1]===0)map.delete(key);else map.set(key,next);
    }
  }
  function norm(map,p0,p1,p2) {
    let re=0,im=0;
    for(const [key,[r,i]] of map) {
      const [a,b,c]=key.split(",").map(Number), rad=2*Math.PI*(a/p0+b/p1+c/p2);
      re+=r*Math.cos(rad)-i*Math.sin(rad);im+=r*Math.sin(rad)+i*Math.cos(rad);
    }
    return Math.hypot(re,im);
  }
  for (const [p0, K1, p1, K2, p2] of primes) for (let caseID = 0; caseID < 8; caseID++) {
    const q1 = 1 + rnd(Math.floor(p0/(8*K1))), q2 = 1 + rnd(Math.floor(p1/(8*K2)));
    const a0 = rnd(p0), M = Math.floor(p0/2) - rnd(19), seen = new Uint8Array(p0);
    let reds=0; for(let x=1;x<=M;x++) if((x*x+7*x+3)%11<5)reds++;
    const select=caseID%4;
    const record = (x, stage) => {
      if (x === 0 || x > M) return;
      check(++seen[x] === 1, "duplicate host point " + x + " in " + stage);
      counts[stage]++;
    };
    for (let b1 = 0; b1*K1 < p0; b1++) {
      const len1 = Math.min(K1, p0-b1*K1), t1 = mod(a0+q1*b1*K1,p0);
      const active1 = len1 === K1 && rnd(4) !== 0;
      if (!active1) {
        for (let i=0;i<len1;i++) record(mod(t1+q1*i,p0),"stoppedOuter");
        continue;
      }
      const a1 = rnd(p1);
      for (let b2=0;b2*K2<p1;b2++) {
        const len2 = Math.min(K2,p1-b2*K2), t2 = mod(a1+q2*b2*K2,p1);
        const active2 = len2 === K2 && rnd(3) !== 0;
        if (!active2) {
          for (let i=0;i<len2;i++) {
            const z = mod(t2+q2*i,p1);
            if (z<K1) record(mod(t1+q1*z,p0),"stoppedInner");
          }
          continue;
        }
        const a2 = rnd(p2), c = 1+rnd(p2-1), N=1+rnd(p2);
        for (let b3=0;b3*N<p2;b3++) {
          const L=Math.min(N,p2-b3*N), W=Math.floor(Math.sqrt(L)), start=mod(a2+c*b3*N,p2);
          let r,d;
          for (r=1;r<=W;r++) {
            d=mod(r*c,p2);
            if (d*2>p2) d-=p2;
            if (Math.abs(d)*(W+1)<=p2) break;
          }
          check(r<=W && d!==0,"short signed step");
          const local=new Uint8Array(L);
          let cellCount=0, splitNorm=0;
          const total=new Map(), difference=new Map();
          for (let block=0;block*r*W<L;block++) for(let rem=0;rem<r;rem++) {
            const base=mod(start+c*(rem+r*W*block),p2);
            for(let n2=-1;n2<=1;n2++) for(let n1=0;n1<=1;n1++) for(let n0=0;n0<=1;n0++) {
              let first=-1,last=-1,original=-1; const cell=new Map();
              for(let k=0;k<W;k++) {
                const t=rem+r*(W*block+k), y=base+k*d-n2*p2, z=t2+q2*y-n1*p1, x=t1+q1*z-n0*p0;
                if(t>=L || y<0 || y>=K2 || z<0 || z>=K1 || x<1 || x>M) continue;
                const directY=mod(start+c*t,p2),directZ=mod(t2+q2*directY,p1),directX=mod(t1+q1*directZ,p0);
                check(y===directY && z===directZ && x===directX,"physical lift mismatch");
                if(first<0) { first=k; original=x; }
                else check(k===last+1 && x===original+(k-first)*q1*q2*d,"non-affine clipped cell");
                last=k;
                check(++local[t]===1,"overlapping signed lift");
                sumSignal(cell,x,z,t,1,p0,p1,p2,select,M,reds);
                sumSignal(difference,x,z,t,-1,p0,p1,p2,select,M,reds);
                counts.clippedLeafSites++;
                record(x,"leaf");
              }
              if(first>=0) { cellCount++; splitNorm+=norm(cell,p0,p1,p2); }
            }
          }
          check(cellCount<=24*(W+1),"cell budget");
          counts.signedCells+=cellCount;
          for(let t=0;t<L;t++) {
            const y=mod(start+c*t,p2), z=mod(t2+q2*y,p1), x=mod(t1+q1*z,p0);
            check(local[t]===Number(y<K2 && z<K1 && x>=1 && x<=M),"incomplete signed grid");
            if(y<K2 && z<K1 && x>=1 && x<=M) {
              sumSignal(total,x,z,t,1,p0,p1,p2,select,M,reds);
              sumSignal(difference,x,z,t,1,p0,p1,p2,select,M,reds);
            }
          }
          check(difference.size===0,"unequal exact cyclotomic group-algebra coefficients");
          counts.correlationBlocks++;counts.comparedCoefficients+=total.size;
          if(total.size) counts.nonzeroBlocks++;
          check(norm(total,p0,p1,p2)<=splitNorm+1e-7*Math.max(1,splitNorm),"triangle failed");
          counts.triangleChecks++;
        }
      }
    }
    for(let x=0;x<p0;x++) check(seen[x]===Number(x>=1 && x<=M),"incomplete full host at "+x);
    counts.trees++;counts.sites+=M;
  }
  return counts;
}
if(typeof module!=="undefined" && require.main===module) process.stdout.write(JSON.stringify(verifyActualPhaseMass(),null,2)+"\n");
