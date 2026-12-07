"use strict";

function run() {
  const check = (x, why) => { if (!x) throw new Error(why); };
  function gcd(a, b) { while (b) [a,b]=[b,a%b]; return a; }
  function prime(n) {
    if (n<2n) return false;
    for (let k=2n;k*k<=n;k++) if (n%k===0n) return false;
    return true;
  }
  const controls={actual_short_paths:0,generic_short_paths:0,
    generic_beyond_old_corridor:0,small_generic_below_cube_root:0,
    tangent_incidents:0,non_diagonal_incidents:0,line_and_dyad_tests:0,
    active_core_slope_rows:0,maximum_integer_lines:0,designed_generic_controls:0};
  const first=[3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n];
  const primes=Array.from({length:2200},(_,i)=>BigInt(i+2)).filter(prime);
  const H=5n, slopes=[];
  for(let l=1n;l<=H;l++)for(let h=l;h<=6n*l;h++)
    if(gcd(h,l)===1n)slopes.push([h,l]);
  function process(B,phi,last,aa,bb,designed=false) {
    const raw=bb*phi-aa*B;
    if (raw<=0n) return;
    const g=gcd(raw,bb*phi), P=bb*phi/g, D=raw/g;
    if(P<5n*D||P>1000n*D) return;
    const lines=new Map(), bins=new Map();
    for(const r of primes) {
      if(r<=last || r*D<=P) continue;
      const U=r*D-P;
      if(6n*U<P || U>2n*P) continue;
      const den=D*U, numer=P*U+P*(P-D);
      const p=numer/den+1n;
      if(p<=r||!prime(p)) continue;
      const E=D*r*p-P*(r+p-1n);
      check(E>0n && E<=U,"strict successor ceiling");
      check((D*r-P)*(D*p-P)===P*(P-D)+D*E,"shifted hyperbola");
      check((bb*phi*(r-1n)*(p-1n)-aa*B*r*p)*D===raw*E,
        "true Euler defect ratio");
      if(designed && r===101n && p===103n)controls.designed_generic_controls++;
      controls.actual_short_paths++;
      if(gcd(r*p,r+p-1n)===1n) {
        controls.generic_short_paths++;
        if(E*r*r>U)controls.generic_beyond_old_corridor++;
        if(E**3n*P<U**3n*D && E*r*r>U)controls.small_generic_below_cube_root++;
      }
      if(H*E>U) continue;
      for(const [h,l] of slopes) {
        const N=h*r+l*p, W=h*r-l*p, X=D*W-(h-l)*P, Y=D*N-(h+l)*P;
        check(Y*Y-X*X===4n*h*l*(P*(P-D)+D*E),"integer line identity");
        if(X*X>4n*l*P*D) continue;
        const slope=h+"/"+l, key=slope+" "+N.toString();
        if(!lines.has(slope)) lines.set(slope,new Set());
        lines.get(slope).add(N.toString());
        controls.tangent_incidents++;
        if(h!==l) controls.non_diagonal_incidents++;
        let lo=1n,ld=1n;
        if(E>=D){while(2n*lo*D<=E)lo*=2n;} else {while(lo*D>ld*E)ld*=2n;}
        const k=key+"@"+lo+"/"+ld;
        if(!bins.has(k))bins.set(k,{n:0n,h,l,lo,ld,rs:[]});
        const entry=bins.get(k);
        for(const r0 of entry.rs)check((r-r0)%l===0n,"line lattice");
        entry.rs.push(r); entry.n++;
      }
    }
    for(const values of lines.values()) {
      // c=2, q>=5, l<=H, h/l<=6, u<=2q: the length bound is <15.
      check(values.size<=16,"count of intercepts");
      controls.active_core_slope_rows++;
      controls.maximum_integer_lines=Math.max(controls.maximum_integer_lines,values.size);
    }
    for(const {n,h,l,lo,ld} of bins.values()){
      if(n>2n)check((n-2n)**2n*h*l*ld<=4n*lo,"shifted-square dyadic count");
      controls.line_and_dyad_tests++;
    }
  }
  for(let mask=0;mask<1<<first.length;mask++){
    let B=1n,phi=1n,last=1n;
    first.forEach((r,i)=>{if(mask&(1<<i)){B*=r;phi*=r-1n;last=r;}});
    for(const [a,b] of [[3n,4n],[2n,3n],[4n,5n],[5n,7n]])process(B,phi,last,a,b);
  }
  // B=1, true reduced rational x=1-1/q; impose Delta=1 or 1/2.
  for(const m of [1n,2n]){
    const P=101n*103n*m-1n, D=(101n+103n-1n)*m;
    process(1n,1n,1n,P-D,P,true);
  }
  check(controls.designed_generic_controls===2,"designed controls");
  check(controls.small_generic_below_cube_root>0 && controls.non_diagonal_incidents>0,
    "generic deep paths and non-diagonal directions occur");
  // Exhaust integer rows in a wider lane, without either prime filter.
  let maxLines=0,maxBin=0,integerPaths=0,integerBins=0;
  for(const [P,D] of [[1200n,1n],[20001n,7n],[9999n,4n]]){
    for(const [h,l] of [[1n,1n],[2n,1n],[3n,2n],[4n,3n]]){
      const cells=new Map(),family=new Set();
      for(let r=P/D+1n;r<=2n*P/D+2n;r++){
        const U=D*r-P;
        const p=(P*U+P*(P-D))/(D*U)+1n, E=D*r*p-P*(r+p-1n);
        if(p<=r || E<=0n || 5n*E>U)continue;
        const N=h*r+l*p, W=h*r-l*p, X=D*W-(h-l)*P;
        if(X*X>16n*l*P*D)continue;
        let lo=1n,ld=1n;
        if(E>=D){while(2n*lo*D<=E)lo*=2n;}else{while(lo*D>ld*E)ld*=2n;}
        const k=N+"@"+lo+"/"+ld;
        if(!cells.has(k))cells.set(k,{lo,ld,n:0n});
        cells.get(k).n++; family.add(N.toString());integerPaths++;
      }
      maxLines=Math.max(maxLines,family.size);
      for(const {lo,ld,n} of cells.values()){
        if(n>2n)check((n-2n)**2n*h*l*ld<=4n*lo,"integer shell count");
        integerBins++;maxBin=Math.max(maxBin,Number(n));
      }
    }
  }
  check(maxLines>=2 && maxBin>=3,"nontrivial integer line and bin multiplicities");
  Object.assign(controls,{integer_lane_incidences:integerPaths,integer_lane_bins:integerBins,
    maximum_integer_control_intercepts:maxLines,maximum_integer_control_bin_size:maxBin});
  return controls;
}
module.exports={run};
if(require.main===module) console.log(JSON.stringify(run(),null,2));
