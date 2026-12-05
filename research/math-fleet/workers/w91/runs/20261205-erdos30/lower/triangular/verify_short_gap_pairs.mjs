// Exhaust all cyclic subsets containing 0 for moduli 2..17, without assuming Sidon.
// Checks both short end gaps, every unordered-pair encoding, and every short threshold.
function replay() {
  let sets=0, arcs=0, singleGapArcs=0, wrappingArcs=0, thresholds=0, fullCoverage=0;
  for (let M=2; M<=17; M++) {
    for (let mask=1;mask<(1<<M);mask+=2) {
      const a=[];
      for (let i=0;i<M;i++) if ((mask>>i)&1) a.push(i);
      const k=a.length;
      if (k<2) continue;
      sets++;
      const g=a.map((u,i)=>(a[(i+1)%k]-u+M)%M),maxH=Math.floor((M-1)/2);
      const known=new Map(), lengths=new Set();
      for (let i=0;i<k;i++) for (let end=0;end<k;end++) {
        const d=(a[end]-a[i]+M)%M,b=(end+k-1)%k;
        if (d===0 || d>maxH) continue;
        arcs++;
        if (i===b) singleGapArcs++;
        if (end<i) wrappingArcs++;
        if (g[i]>d || g[b]>d) throw Error("first or last gap");
        const code=Math.min(i,b)*k+Math.max(i,b);
        if (known.has(code) && known.get(code)!==d) throw Error("reversed lengths");
        known.set(code,d);
        lengths.add(d);
      }
      for (let H=0;H<=maxH;H++) {
        thresholds++;
        const represented=[...lengths].filter(d=>d<=H).length;
        const short=g.filter(v=>v<=H).length;
        if (represented>short*(short+1)/2) throw Error("triangular capacity");
        if (represented===H) fullCoverage++;
      }
    }
  }
  const negativeControl={modulus:5,marks:[0,1,2,3,4],H:4,
    startGap:0,endGap:2,forwardLength:3,reversedLength:4};
  const t=negativeControl;
  if ((t.marks[t.endGap+1]-t.marks[t.startGap]+t.modulus)%t.modulus!==t.forwardLength ||
      (t.marks[t.startGap+1]-t.marks[t.endGap]+t.modulus)%t.modulus!==t.reversedLength) {
    throw Error("negative control");
  }
  return {maximumModulus:17,sets,arcs,singleGapArcs,wrappingArcs,thresholds,fullCoverage,negativeControl};
}

console.log(JSON.stringify(replay(),null,2));
