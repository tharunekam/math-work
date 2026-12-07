function check() {
  const totals = {supportedFamilies:0, guaranteedLifts:0, improvements:0, boundaryExamples:0};
  for (let n=1; n<=6; n++) for (let p=n+1; p<=2*n+5; p++) {
    for (let mask=1; mask<2**p; mask+=2) {
      const points=[];
      for (let x=0; x<p; x++) if (mask & 2**x) points.push(x);
      if (points.length>5) continue;
      const has=new Set(points);
      for (let k=2; k<=5; k++) {
        const rows=[];
        for (let d=1; d<=n; d++) {
          const start=points.find(x => Array.from({length:k},(_,j)=>(x+j*d)%p).every(y=>has.has(y)));
          if (start!==undefined) rows.push({d,start});
        }
        if (!rows.length) continue;
        totals.supportedFamilies++;
        const steps=rows.flatMap(({d})=>Array(k-1).fill(d)).sort((x,y)=>y-x);
        const cost=steps.slice(0,points.length).reduce((a,b)=>a+b,0);
        const canCut=points.some(c=>rows.every(({d,start})=>{
          const first=(start-c+p)%p;
          return first+(k-1)*d<p;
        }));
        if (p>cost) {
          if (!canCut) throw Error("missing simultaneous cut");
          totals.guaranteedLifts++;
          if (p<=points.length*rows[rows.length-1].d) totals.improvements++;
        } else if (p===cost && !canCut) totals.boundaryExamples++;
      }
    }
  }
  return totals;
}
console.log(JSON.stringify(check(),null,2));
