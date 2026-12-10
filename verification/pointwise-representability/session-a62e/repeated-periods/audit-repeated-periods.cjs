/* Independent finite audit for sess-20261210-0100-a62e, repeated periods.
 * Run with Node 18+ as: node audit-repeated-periods.cjs
 * No external dependencies, network access, Lean objects or theorem extraction.
 * Prior mathematics: sess-20261208-0538-137e and sess-20261208-1450-91c7b2.
 * Row and column inputs belong to sess-20261210-0106-062e and
 * sess-20261210-0037-a639. This audit only tests their translated composition.
 */
"use strict";
function audit() {
  function check(b, msg) { if (!b) throw Error(msg); }
  const pow9 = b => 9n ** BigInt(b);
  const pow25 = d => 25n ** BigInt(d);
  const mod = (x, m) => (x % m + m) % m;
  const shapes = [null, [4,4], [4,1], [1,1]];
  const val3ok = r => r % 3n !== 0n || (r % 9n === 0n && r % 27n !== 0n);
  function columns(n, beta) {
    const ds = [];
    for (let d = 0; d < 9; ++d) {
      const x = Number((n % 27n + 27n - BigInt(beta) * pow25(d) % 27n) % 27n);
      if (x % 3 !== 0 || (x !== 0 && x % 9 === 0)) ds.push(d);
    }
    check(ds.length === (n % 3n === 1n ? 2 : 9), "column count");
    check(new Set(ds).size === ds.length, "column uniqueness");
    return ds;
  }
  function gcd(x,y) {
    while (y !== 0n) { const z = x % y; x = y; y = z; }
    return x;
  }
  const out = {
    status: "PASS finite arithmetic checks only",
    scope: "Conditional translated t-by-t family. No Lean verdict or general uniform row count follows.",
    claim: "393eb249cab8ef28e6d0aa4a20774e0e749eb6c2",
    endpoint: "t>=1, M>=13, n>8*9^((M+1)*t), 4 does not divide n",
    indexing: "b=t+1+i*M+u, d=9*j+d0, 0<=i,j<t, 0<=u<M, 0<=d0<9, k=t+1"
  };

  // Translate every column, including the rejected ones. Use feasible true
  // natural differences to check the valuation without modular subtraction.
  check(pow25(9) % 27n === 1n, "period 9 mod 27");
  const big = 108n * pow25(9 * 64);
  let columnChecks = 0, goodChecks = 0, badChecks = 0;
  for (let u = 0; u < 27; ++u) for (const beta of [1,4]) {
    const n = big + BigInt(u);
    const ds = columns(n,beta);
    for (let j = 0; j < 64; ++j) for (let d0 = 0; d0 < 9; ++d0) {
      const d = 9*j + d0;
      const right = BigInt(beta) * pow25(d);
      check(right % 27n === (BigInt(beta)*pow25(d0)) % 27n, "translated residue");
      for (const alpha of [1,4]) for (const b of [2,3,11,88]) {
        const r = n - BigInt(alpha)*pow9(b) - right;
        check(r > 0n && val3ok(r) === ds.includes(d0), "translated column");
        if (ds.includes(d0)) {
          check(u%3 === 1 ? r%9n === 0n && r%27n !== 0n : r%3n !== 0n, "valuation branch");
          ++goodChecks;
        } else ++badChecks;
        ++columnChecks;
      }
    }
  }
  out.mod27 = {residue_classes:27, coefficients:[1,4], column_blocks:64,
    first_exponents:[2,3,11,88], checks:columnChecks, admitted:goodChecks, rejected:badChecks};

  // Separate endpoint bounds from the finite enumeration of entire grids.
  check(pow25(9) <= pow9(14) && pow9(13) < pow25(9), "power comparison");
  let boundaryPairs = 0, last9 = 1n, last25 = 1n, separation = 3n;
  for (let t = 1; t <= 1024; ++t) {
    last9 *= pow9(14);
    last25 *= pow25(9);
    separation *= 3n;
    check(last25 <= last9 && BigInt(9*t) <= separation, "size or separation");
    for (let M = 13; M <= 512; ++M) {
      const max = (M+1)*t;
      const b0 = t+1, k = t+1;
      check(b0 >= 2 && k+1 <= 2*b0, "lower row");
      check(b0+(t-1)*M+(M-1) === max && max >= 14*t, "last row");
      check(9*(t-1)+8 === 9*t-1, "last column");
      ++boundaryPairs;
    }
  }
  // Negative controls concern the method, not impossibility of other bounds.
  const smallN = 8n * pow9(130) + 5n;
  check(smallN%4n === 1n && columns(smallN,4).includes(8) &&
    4n*pow9(130)+4n*pow25(89) > smallN, "M=12 endpoint control");
  let badAtOne = false;
  for (let v=0;v<27;++v) {
    const n = 108n * pow25(9) + BigInt(v);
    for (const d of columns(n,1)) if (!val3ok(n-9n-pow25(d))) badAtOne = true;
  }
  check(badAtOne,"b=1 control");
  check(shapes.slice(1).every(([a,b]) => mod(-a-b,4)!==1), "4 divides n control");
  out.boundaries = {M:[13,512], t:[1,1024], pairs:boundaryPairs,
    power_25_9:String(pow25(9)),power_9_14:String(pow9(14)),
    negative_controls:["M=12,t=10,delta=5 last offset infeasible","b=1 can lose the column property",
      "4|n leaves no admissible shape for remainder 1 mod 4"]};

  // Exhaust all pairs in each small grid, independent of prime filtering.
  let gridCount=0, pairCount=0;
  for (const M of [13,15,42]) for (const t of [1,2,3,4]) {
    const max=(M+1)*t;
    for (const [a,beta] of shapes.slice(1)) {
      const n=8n*pow9(max)+BigInt(shapes.findIndex(x=>x && x[0]===a && x[1]===beta));
      const seen = new Set();
      for (let i=0;i<t;++i) for (let u=0;u<M;++u) {
        const b=t+1+i*M+u;
        const left=BigInt(a)*pow9(b);
        check(b<=max && t+2<=2*b && Math.floor((b-t-1)/M)===i && (b-t-1)%M===u, "row decoder");
        for (let j=0;j<t;++j) for(let d0=0;d0<9;++d0) {
          const d=9*j+d0;
          check(d<3**(t+1) && Math.floor(d/9)===j && d%9===d0, "column decoder");
          const r=n-left-BigInt(beta)*pow25(d);
          check(r>0n && r%4n===1n && !seen.has(r), "distinct positive parity residual");
          seen.add(r);
          ++pairCount;
        }
      }
      check(seen.size===M*9*t*t,"grid count");
      ++gridCount;
    }
  }
  out.complete_grids = {M:[13,15,42],t:[1,2,3,4],shapes:shapes.slice(1),
    grids:gridCount,distinct_pair_checks:pairCount};

  // Generate the inert primes independently by trial division. For each
  // prime construct a partial discrete logarithm lookup by direct orbit.
  const primes = [];
  for (let p=7;p<=9239;p+=4) {
    let prime=true;
    for(let q=3;q*q<=p;q+=2) if(p%q===0){prime=false;break;}
    if(!prime)continue;
    const log=new Int16Array(p);
    let x=1, m=0;
    do { check(!log[x],"orbit duplicate"); log[x]=++m; x=x*9%p; } while(x!==1);
    check((p-1)%m===0 && ((p+1)/4*4)%p===1,"orbit and inverse");
    primes.push({p,m,log});
  }
  check(primes.length===575 && primes[574].p===9239,"prime census");
  const model = (M,limit,R,mode) => {
    const ps=primes.filter(z=>z.p<=limit);
    const prod=ps.reduce((v,z)=>v*BigInt(z.p),1n);
    const union=M-ps.reduce((v,z)=>v+Math.ceil(M/z.m),0);
    if(mode==="union") check(R===union,"union budget");
    if(mode==="coprime") check(M===15 && ps.length===2 && ps[0].m===3 && ps[1].m===5 && R===8,
      "coprime exact counts");
    const result={M,limit,prime_count:ps.length,R,mode,
      selection:mode==="sample"?"omit impossible classes":"insert residue 0 for impossible classes",
      samples:[]};
    for(const t of [1,2,3]) {
      const base=8n*pow9((M+1)*t);
      const pows=Array.from({length:(M+1)*t+1},(_,u)=>pow9(u));
      const ds25=Array.from({length:9*t},(_,u)=>pow25(u));
      let windows=0,min=M,max=0,rows=0,selected=0,missing=0,translated=0;
      let two=0,nine=0,testedRows=0;
      for(let delta=1;delta<=108;++delta){
        if(delta%4===0)continue;
        const n=base+BigInt(delta), [a,beta]=shapes[delta%4];
        const ds=columns(n,beta), seen=new Set();
        if(ds.length===2)++two;else ++nine;
        for(let j=0;j<t;++j)for(const d0 of ds){
          const d=9*j+d0;
          const target=n-BigInt(beta)*ds25[d];
          const f=ps.map(({p,log})=>{
            const y=Number(target%BigInt(p))*(a===4?(p+1)/4:1)%p;
            return log[y]-1;
          });
          for(let i=0;i<t;++i){
            const shift=t+1+i*M;
            const allowed=new Uint8Array(M).fill(1);
            for(let l=0;l<ps.length;++l){
              const m=ps[l].m;
              let v=f[l];
              if(v<0){
                ++missing;
                if(mode==="sample")continue;
                v=0;
              }
              const g=(m*shift+v-shift)%m;
              check(g===mod(v-shift,m),"shifted forbidden class");
              ++translated;
              for(let u=g;u<M;u+=m)allowed[u]=0;
            }
            let count=0;
            for(let u=0;u<M;++u){
              const b=shift+u;
              const r=target-BigInt(a)*pows[b];
              const direct=gcd(r,prod)===1n;
              ++testedRows;
              check(r>0n && r%4n===1n && val3ok(r),"residual conditions");
              if(mode==="sample") check(direct===Boolean(allowed[u]),"sample window classification");
              if(!allowed[u])continue;
              check(direct,"prime divisibility");
              ++count;
              if(count>R)continue;
              check(!seen.has(r),"repeated residual");
              seen.add(r);
              ++selected;
            }
            check(count>=R && (mode!=="coprime" || count===8),"local count");
            ++windows;
            rows+=count;
            min=Math.min(min,count);
            max=Math.max(max,count);
          }
        }
        const expected=(n%3n===1n?2:9)*R*t*t;
        check(seen.size===expected,"fixed-input injected family cardinality");
      }
      check(two===27 && nine===54 && selected===540*R*t*t && windows===540*t*t,"census");
      check(testedRows===M*windows,"row census");
      result.samples.push({t,direct_gcd_checks:testedRows,admissible_inputs:two+nine,inputs_two:two,inputs_nine:nine,
        windows,min_rows:min,max_rows:max,available_rows:rows,selected_distinct_residuals_by_input_sum:selected,
        absent_classes_before_padding:missing,translated_classes:translated});
    }
    return result;
  };
  out.examples = {
    inputs:"n=8*9^((M+1)*t)+delta, delta=1,...,108 excluding multiples of four",
    toy_models:"Union uses per-prime ceiling bounds. Coprime uses the full 3-by-5 period.",
    sample_limit:"The 9239 examples use the actual finite windows only. No Counted 42 R is asserted.",
    cases:[model(13,11,5,"union"),model(15,11,8,"coprime"),model(42,59,1,"union"),
      model(42,9239,4,"sample")]
  };
  return out;
}
if (typeof module !== "undefined") module.exports={audit};
if (typeof require === "function" && typeof module !== "undefined" && require.main === module)
  process.stdout.write(JSON.stringify(audit(),null,2)+"\n");
