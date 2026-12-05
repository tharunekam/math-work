"use strict";

// All residue-field multiplication is performed with exact BigInts.
function checkDegree(minors) {
  const p = 102543251n;
  const reduce = x => (x % p + p) % p;
  const verify = (ok, description) => { if (!ok) throw Error(description); };
  for (let i = 2n; i*i <= p; i++) verify(p % i !== 0n, "composite modulus");

  function modularPower(x, exponent) {
    let result = 1n;
    for (; exponent; exponent >>= 1n, x=reduce(x*x)) {
      if (exponent & 1n) result = reduce(result*x);
    }
    return result;
  }

  // The quadratic parameter field has basis 1,S and S²+uS+v = 0.
  const u=79455653n, v=42889320n;
  verify(modularPower(reduce(u*u-4n*v),(p-1n)/2n) === p-1n,
         "parameter polynomial must be irreducible");
  function plus(x,y) { return [reduce(x[0]+y[0]), reduce(x[1]+y[1])]; }
  function times(x,y) {
    const z=x[1]*y[1];
    return [reduce(x[0]*y[0]-v*z), reduce(x[0]*y[1]+x[1]*y[0]-u*z)];
  }
  function evaluate(coefficients,x) {
    let value=[0n,0n];
    for (let i=coefficients.length-1;i>=0;i--) {
      value=plus(times(value,x),[BigInt(coefficients[i]),0n]);
    }
    return value;
  }
  const equal=(a,b)=>a[0]===b[0] && a[1]===b[1];
  const values=[[reduce(-46443394n),0n],[reduce(-79187456n),0n],[0n,1n]];
  const roots=[[[53258434n,0n]],[[28882333n,0n]],
    [[102543250n,71051005n],[0n,59641344n],[0n,50048721n]]];
  const discriminants=[];
  for (let i=0;i<3;i++) {
    const z=values[i];
    for (const key of ["F0","F1","F2"]) {
      verify(equal(evaluate(minors[key],z),[0n,0n]),"minor at parameter");
    }
    const d=evaluate([1,1,1,1],z), c2=evaluate([0,1,1,1],z);
    const c1=evaluate([0,0,1,1],z),c0=evaluate([0,0,0,1],z);
    verify(!equal(d,[0n,0n]),"zero denominator");
    for (const t of roots[i]) {
      const atRoot=plus(times(plus(times(plus(times(d,t),c2),t),c1),t),c0);
      verify(equal(atRoot,[0n,0n]),"linear root");
    }
    if(i<2){
      const r=roots[i][0][0], inv=modularPower(d[0],p-2n);
      const b=reduce(c2[0]*inv+r), c=reduce(c1[0]*inv+r*b);
      const disc=reduce(b*b-4n*c);
      verify(modularPower(disc,(p-1n)/2n)===p-1n,"remaining quadratic has a base root");
      discriminants.push(String(disc));
    } else {
      verify(new Set(roots[i].map(a=>a.join(","))).size===3,"duplicate quadratic-field roots");
    }
  }
  const cubics=[
    [13651282,40695071,33186614,61800063],
    [40607195,25414095,38846076,26384370],
    [9146879,18335734,99310777,18274544]
  ];
  for(let j=0;j<3;j++) {
    for(let i=0;i<3;i++) {
      verify(equal(evaluate(cubics[j],values[i]),roots[i][i===2?j:0]),"interpolation mismatch");
    }
    verify(cubics[j][3]!==0,"quadratic unexpectedly suffices");
  }
  return {prime:String(p),discriminants,field_sizes:[String(p),String(p*p)],
          leading_coefficients:cubics.map(c=>c[3]),minimum_degree:3};
}

if (typeof require!=="undefined" && require.main===module) {
  const src=require("node:fs").readFileSync(require("node:path").join(__dirname,"finite-packing","BoseFourPointIdentity.lean"),"utf8");
  const names=["F0","F1","F2"],minors={};
  for(const name of names){
    const line=src.split("\n").find(s=>s.startsWith("def "+name+" : Poly := ["));
    if(!line || !line.endsWith("]"))throw Error("missing integer coefficient array "+name);
    minors[name]=line.slice(line.indexOf("[")+1,-1).split(",");
  }
  console.log(JSON.stringify(checkDegree(minors),null,2));
}
