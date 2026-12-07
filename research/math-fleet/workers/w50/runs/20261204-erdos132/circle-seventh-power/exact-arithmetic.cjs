function runChecks() {
  let entries=0,smallBranch=0,largeBranch=0,overlapFailures=0;
  const ceil=(a,b)=>a<=0n?0n:(a+b-1n)/b;
  const max=(a,b)=>a>b?a:b;
  function check(m,d,s) {
    const q=4n*d/m, t=q+1n;
    // The real function m/t-2D/t² increases up to 4D/m and decreases afterwards.
    const probes=new Set([1n,s,q,t].filter(v=>v>0n&&v<=s));
    let need=0n;
    for(const j of probes)need=max(need,ceil(j*m-2n*d,j*j));
    if(s<=30n) {
      let all=0n;
      for(let j=1n;j<=s;j++)all=max(all,ceil(j*m-2n*d,j*j));
      if(all!==need)throw Error("incorrect integer incidence maximum");
    }
    if(need**3n*m**2n>220n**3n*d**4n){overlapFailures++;return;}
    entries++;
    if(s*m<=4n*d){smallBranch++;return;}
    largeBranch++;
    if(!(t*m>4n*d&&t*m<=7n*d&&2n*m*m<=49n*d*need))throw Error("sample estimate");
    if(m**8n>5390n**3n*d**7n||m**8n>(40n*d)**7n)throw Error("seventh power");
  }
  for(let m=3n;m<=100n;m++)for(let d=ceil(m,3n);d<=3n*m;d++)for(let s=0n;s<=15n;s++)check(m,d,s);
  for(const exponent of [7n,14n,21n,35n,70n,140n]) {
    const u=10n**(exponent/7n), m=u**7n;
    for(const v of [1n,2n,4n,8n,12n,24n,40n,80n,200n]) {
      const d=max(ceil(m,3n),ceil(u**8n,v));
      const t=4n*d/m;
      for(const s of [1n,t-1n,t,t+1n,2n*t,10n*t])if(s>=0n)check(m,d,s);
    }
  }
  return {approvedCases:entries,smallRadialCount:smallBranch,seventhPowerCases:largeBranch,incompatibleAngularPremises:overlapFailures,largestSiteCountDigits:141,coefficientCheck:(5390n**3n<40n**7n)};
}

console.log(JSON.stringify(runChecks(),null,2));
