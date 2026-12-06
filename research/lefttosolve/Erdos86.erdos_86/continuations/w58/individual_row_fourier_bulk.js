"use strict";

// Run with node individual_row_fourier_bulk.js. All comparisons are integral.
function check(p, label) { if (!p) throw Error(label); }
function popcount(x) {
  let count = 0;
  for (; x; x &= x - 1) count++;
  return count;
}
function vertices(n) { return Array.from({length: 1 << n}, (_, x) => x); }
function axes(n, subset) {
  return Array.from({length:n}, (_, i) => i).filter(i => subset >> i & 1);
}

function checkPrices(rows,n,prices,rcpt) {
  const N=1<<n, P=prices.reduce((a,b)=>a+b,0);
  // Common multiple of the conditioning denominators; n is at most three.
  const L=prices.reduce((a,b)=>a*(P-b),1);
  const mu=prices.reduce((s,b,i)=>s+b*Math.max(0,2*rows[i].reduce((a,v)=>a+v,0)-N),0);
  let bulk=0, defect=0;
  for(let x=0;x<N;x++){
    const h=prices.map((v,i)=>prices.reduce((s,b,j)=>
      s+(j===i?0:b*rows[i][x^(1<<j)]),0)*L/(P-v));
    const w=h.map((v,i)=>v*rows[i][x]);
    let full=0, z=0, single=0, cost=0;
    for(let i=0;i<n;i++){
      const a=prices[i];
      z+=a*w[i];
      single+=a*a*w[i];
      cost+=a*(2*P-3*a)*w[i]*(L-h[i]);
      bulk+=a*h[i]*(L-h[i]);
      for(let j=i+1;j<n;j++)
        full+=a*prices[j]*rows[i][x]*rows[j][x]*rows[i][x^(1<<j)]*rows[j][x^(1<<i)];
    }
    check(z*z<=L*single+cost+2*L*L*full,"unequal-weight vertex bound");
    defect+=full;
    rcpt.weightedVertexBounds++;
  }
  check(2*P*N*bulk+2*N*L*L*defect>=L*L*mu*Math.max(0,mu-Math.max(...prices)*N),
    "unequal-weight spectral bound");
  rcpt.weightedGlobalBounds++;
}

const byDimension = [];
for (let n = 1; n <= 3; n++) {
  const cube = vertices(n), N = cube.length, full = N-1, all = axes(n, full);
  const edgeCount = n*N/2, graphCount = 2**edgeCount;
  const rcpt = {n, graphs:graphCount, squareFree:0, resamplingIdentities:0, eligibleSubsets:0,
    squareFreeSubsets:0, vertexBounds:0, walshIdentities:0, weightedVertexBounds:0, weightedGlobalBounds:0};
  for (let mask = 0; mask < graphCount; mask++) {
    const rows = all.map(() => Array(N).fill(0));
    let bit = 0;
    for (const i of all) for (const x of cube) if (!(x >> i & 1)) {
      rows[i][x] = rows[i][x ^ (1<<i)] = mask >> bit & 1;
      bit++;
    }
    let free = true;
    const squares = new Map();
    for (const i of all) for (const j of all) if (i<j) {
      const v = cube.map(x => rows[i][x]*rows[j][x]*rows[i][x^(1<<j)]*rows[j][x^(1<<i)]);
      squares.set(i*n+j,v);
      if (v.includes(1)) free = false;
    }
    if (free) rcpt.squareFree++;
    if(n>=2) for(let r=0;r<n;r++) checkPrices(rows,n,all.map(i=>1+3*((i+r)%n)),rcpt);
    const walsh = rows.map(row => cube.map(S => cube.reduce((a,x) =>
      a + (2*row[x]-1)*(popcount(x&S)%2 ? -1 : 1), 0)));
    const surplus = rows.map(row => Math.max(0, 2*row.reduce((a,b)=>a+b,0)-N));
    for (const subset of cube) {
      const T = axes(n,subset), m=T.length, k=m-1;
      if (m<2) continue;
      rcpt.eligibleSubsets++;
      if (free) rcpt.squareFreeSubsets++;
      const h = T.map(i => cube.map(x => T.reduce((s,j)=>s+(j===i?0:rows[i][x^(1<<j)]),0)));
      let B=0, Q=0, Z=0, Z2=0, defect=0;
      const mu = T.reduce((sum,i)=>sum+surplus[i],0);
      for (let a=0; a<m; a++) {
        const i=T[a], rest=subset^(1<<i);
        for(const x of cube) {
          let diff=0;
          for(const j of T) if(j!==i) for(const l of T) if(l!==i)
            diff+=(rows[i][x^(1<<j)]-rows[i][x^(1<<l)])**2;
          check(diff===2*h[a][x]*(k-h[a][x]),"two independent parallel samples");
          rcpt.resamplingIdentities++;
        }
        const spatial = h[a].reduce((sum,c)=>sum+c*(k-c),0);
        const spectral = cube.reduce((sum,S)=>{
          const t=popcount(S&rest);
          return sum+t*(k-t)*walsh[i][S]**2;
        }, 0);
        check(N*spatial===spectral,"row Walsh identity");
        rcpt.walshIdentities++;
        B+=spatial;
      }
      for (const x of cube) {
        let localZ=0, localQ=0, localDefect=0, localPairs=0;
        for (let a=0; a<m; a++) {
          const i=T[a], w=rows[i][x]*h[a][x];
          localZ+=w;
          localQ+=w*(k-h[a][x]);
          for (let b=a+1; b<m; b++) {
            localPairs+=w*rows[T[b]][x]*h[b][x];
            localDefect+=squares.get(i*n+T[b])[x];
          }
        }
        check(localPairs<=k*localQ+k*k*localDefect,"weighted pair charge");
        check(localZ**2<=k*localZ+(2*m-3)*localQ+2*k*k*localDefect,"vertex bound");
        rcpt.vertexBounds++;
        Z+=localZ; Z2+=localZ**2; Q+=localQ; defect+=localDefect;
      }
      check(Z>=k*mu && Q<=B,"averaged masses");
      check(N*Z2>=Z**2,"Jensen");
      check((2*m-3)*N*Q+2*N*k*k*defect>=Z**2-N*k*Z,"rooted mass bound");
      check((2*m-3)*N*B+2*N*k*k*defect>=k*k*mu*Math.max(0,mu-N),
        "positive excess and bulk spectrum");
    }
  }
  byDimension.push(rcpt);
}
console.log(JSON.stringify({byDimension,kernelChecked:false},null,2));
