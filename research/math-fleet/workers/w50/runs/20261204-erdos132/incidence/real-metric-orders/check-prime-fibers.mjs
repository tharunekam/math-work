function residueProfile(p) {
  const bySize = [];
  for (let t = 0; t <= p+2; t++) {
    const e = Array(p).fill(0);
    let checked = 0, allDouble = 0, boundaryShapes = 0;
    function visit(i, left) {
      if (i+1 < p) {
        for (let v=0; v<=left; v++) { e[i]=v; visit(i+1,left-v); }
        return;
      }
      e[i]=left;
      checked++;
      for (let d=1; 2*d<p; d++) {
        let corr=0;
        for (let j=0;j<p;j++) corr+=e[j]*e[(j+d)%p];
        if (corr<p+2) return;
      }
      allDouble++;
      if (e.filter(v=>v===2).length===1 && e.filter(v=>v===1).length===p-1) boundaryShapes++;
    }
    visit(0,t);
    if (t<=p && allDouble!==0) throw Error("early profile");
    if (t===p+1 && (allDouble!==p || boundaryShapes!==p)) throw Error("borderline profile");
    bySize.push({sites:p+t,checked,allDouble,boundaryShapes});
  }
  return {prime:p,bySize};
}
console.log(JSON.stringify([3,5,7,11].map(residueProfile),null,2));
