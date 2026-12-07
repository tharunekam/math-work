function residues(mask,q) {
  const sites=[];
  for (let i=0;i<q;i++) if (mask & (1<<i)) sites.push(i);
  return sites;
}
function gcd(x,y) {
  while (y) [x,y]=[y,x%y];
  return x;
}
function checkPeriods() {
  let hosts=0, placements=0, single=0, two=0, pure=0;
  for (let h=2;h<=6;h++) {
    for (let q=h;q<=15;q+=h) for (let mask=1;mask<1<<q;mask++) {
      const A=residues(mask,q);
      if (h*A.length!==q) continue;
      hosts++;
      const mod=n=>(n%q+q)%q;
      const corr=t=>A.filter(a=>mask & (1<<mod(a+t))).length;
      const delta=t=>2*(A.length-corr(t));
      for (let d=0;d<q;d++) {
        let eps=0;
        for (let k=1;k<h;k++) eps=Math.max(eps,corr(k*d));
        if (delta(h*d)>2*h*(h-1)*eps) throw Error("tiling bound");
      }
      for (let x=0;x<q;x++) {
        placements++;
        let one=false;
        for (const a of A) for (let k=1;k<h;k++) one ||= corr(k*(x-a))>0;
        if (one) {single++;continue;}
        let twoAnchors=false;
        for (const a of A) for (const b of A) for (let k=2;k<h;k++)
          twoAnchors ||= corr(k*x-(k-1)*a-b)>0;
        if (twoAnchors) {two++;continue;}
        if (!A.every(a=>(a-A[0])%h===0) || gcd(mod(x-A[0]),h)!==1)
          throw Error("unclassified critical host");
        for (let e=0;e<h;e++) if ((e-A[0])%h!==0) {
          let repair=false;
          for (let k=1;k<h;k++) repair ||= corr(k*x-(k-1)*A[0]-e)>0;
          if (!repair) throw Error("one exceptional seed");
        }
        pure++;
      }
    }
  }
  return {hosts,placements,single,two,pure};
}
function checkCubicResidues() {
  let histograms=0,worst=0;
  for(let a=0;a<=32;a++) for(let b=0;b<=32;b++) for(let c=0;c<=32;c++) {
    const n=a+b+c;
    if (!n) continue;
    histograms++;
    const zero=a*a*a+b*b*b+c*c*c+6*a*b*c;
    if (4*zero<n*n*n) throw Error("nonunit triple minimum");
    worst=Math.max(worst,(n*n*n-zero)/(n*n*n));
  }
  return {histograms,maxUnitFraction:worst};
}
function phaseMixtures() {
  let cases=0,twoOnly=0,singlePhase=0;
  for (let h=2;h<=12;h++) for (let mask=1;mask<(1<<h);mask++) {
    const active=residues(mask,h);
    for (let x=0;x<h;x++) {
      cases++;
      if (active.some(a=>gcd(Math.abs(x-a),h)>1 || x===a)) continue;
      let two=false;
      for (const a of active) for (const b of active)
        for (let k=2;k<h;k++) two ||= (k*x-(k-1)*a-b)%h===0;
      if (two) twoOnly++;
      else {
        if (active.length!==1) throw Error("mixture gate");
        singlePhase++;
      }
    }
  }
  return {phaseMixturePlacements:cases,twoAnchorOnly:twoOnly,singlePhase};
}
console.log(JSON.stringify({...checkPeriods(),...checkCubicResidues(),...phaseMixtures()}));
