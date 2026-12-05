"use strict";

function verifyFiniteSmoothing() {
  // In units 1/(6h^4), the difference of two independent triangular
  // densities is the cardinal cubic B-spline with knot spacing h.
  function spline(d,h) {
    const cube=t=>Math.max(0,t)**3;
    return cube(d+2*h) - 4*cube(d+h) + 6*cube(d) - 4*cube(d-h) + cube(d-2*h);
  }
  for(let h=1;h<=32;h++) {
    let sum=0;
    for(let d=-2*h;d<=2*h;d++) {
      const v=spline(d,h);
      if(v<0 || v>4*h**3) throw Error("kernel range");
      sum+=v;
    }
    if(sum!==6*h**4) throw Error("periodization");
  }
  let sets=0, tests=0;
  function check(A) {
    const n=A.length, span=A[n-1]-A[0];
    let maxH=span+1;
    for(let H=1;H<=maxH;H++) {
      let P=0;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(A[j]-A[i]<=H)P++;
      if(P*P>4*n*H)throw Error("short difference count");
      tests++;
    }
    for(let h=1;h<=5;h++) {
      let primitive=0,shared=0;
      const histogram=new Map(), diffs=new Set();
      for(const a of A)for(const b of A)diffs.add(a-b);
      for(const a of A)for(const b of A)for(const c of A)for(const e of A) {
        const d=a+b-c-e, v=spline(d,h);
        histogram.set(d,(histogram.get(d)||0)+1);
        if(a===c||a===e||b===c||b===e) shared+=v;
        else primitive+=v;
      }
      for(const [d,count] of histogram) {
        if(d===0 ? count!==2*n*n-n : diffs.has(d) ? count!==4*n-4 : count>2*n)
          throw Error("exact difference fibre");
      }
      if(primitive>2*n*6*h**4 || shared>4*n**3*4*h**3) throw Error("quartic budget");
      tests++;
    }
    sets++;
  }
  function traverse(A,start) {
    check(A);
    for(let x=start;x<=22;x++) {
      let row=[...A,x], sums=new Set(), good=true;
      for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++) {
        const t=row[i]+row[j]+row[k];
        if(sums.has(t))good=false;
        sums.add(t);
      }
      if(good)traverse(row,x+1);
    }
  }
  traverse([0],1);
  // N >= 2^30 gives r <= 1/80, since 2*80³ <= 2^20, and sqrt(2)<10/7.
  // Return the exact rational bound at these pessimistic endpoints.
  const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
  const mul=(a,b)=>[a[0]*b[0],a[1]*b[1]];
  const one=[1n,1n], r=[1n,80n], c=[280123409n,10n**9n];
  const t1=add(add(one,mul([3n,1n],r)),[3n,2n**30n]);
  const t2=add(add(one,mul([80n,21n],r)),mul([2n,3n],mul(r,r)));
  const result=add(add(mul(c,mul(t1,t2)),[2n,1024n]),[2n,3n*2n**20n]);
  if(2n*80n**3n>2n**20n||2n*7n**2n>=10n**2n||
     result[0]*1000n>=307n*result[1]) throw Error("endpoint at 2^30");
  const r2=[1n,1024n], v1=add(add(one,r2),[1n,2n**47n]);
  const v2=add(add(one,mul([80n,21n],r2)),mul([2n,3n],mul(r2,r2)));
  const vertex=mul([2n*10n**9n,574636066n],mul(v1,v2));
  if(2n**3n*1024n**9n>2n**94n || 2n*vertex[0]>=7n*vertex[1]) throw Error("White bound at 2^47");
  return {finite_vertex_from:"2^47", finite_vertex_n_cubed_over_N:"7/2",
    vertex_numerator:String(vertex[0]), vertex_denominator:String(vertex[1]), anchored_B3_subsets_of_0_to_22:sets, finite_tests:tests,
    integer_kernel_widths:32, universal_from:"2^30", bound:"307/1000",
    rational_numerator:String(result[0]),rational_denominator:String(result[1])};
}
if(typeof require!=="undefined" && require.main===module) {
  console.log(JSON.stringify(verifyFiniteSmoothing(),null,2));
}
