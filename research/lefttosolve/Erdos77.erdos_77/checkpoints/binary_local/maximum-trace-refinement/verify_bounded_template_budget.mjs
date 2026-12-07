function auditWeightedTemplates() {
  const result = [];
  for (let n = 1; n <= 5; n++) {
    const subsets = 1 << n, edges = [];
    for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) edges.push([i,j]);
    const graphCount = 1 << edges.length, exponent = Math.ceil(Math.log2(n));
    const sum = Array.from({length: subsets}, (_, mask) =>
      Array.from({length: subsets}, (_, s) => {
        let val=0;
        for (let i=0; i<n; i++) if (s & (1<<i)) val += 1+((mask>>i)&1);
        return val;
      }));
    const output = {vertices:n,labelledGraphs:graphCount,weightAssignmentsPerGraph:subsets**2,p:exponent,
      quartetExponent:Math.ceil(Math.log(n)/Math.log(4)),verifiedQuartetBudget:0,
      assignments:0,validBudget:0,equality:0,linearFailures:0,linearFailingGraphs:0,unitLinearFailingGraphs:0,quadraticFailures:0};
    const cap = (cliques,mask) => cliques.reduce((m,s)=>Math.max(m,sum[mask][s]),0);
    for(let g=0; g<graphCount; g++) {
      const red=[],blue=[];
      for(let s=1; s<subsets; s++) {
        let hasRed=false,hasBlue=false;
        for(let bit=0;bit<edges.length;bit++) {
          const [i,j]=edges[bit];
          if ((s & (1<<i)) && (s & (1<<j))) {
            if(g & (1<<bit)) hasRed=true; else hasBlue=true;
          }
        }
        if(!hasBlue) red.push(s);
        if(!hasRed) blue.push(s);
      }
      const A=sum.map((_,a)=>cap(red,a)),B=sum.map((_,b)=>cap(blue,b));
      let linearFailing=false;
      for(let a=0; a<subsets; a++) for(let b=0; b<subsets; b++) {
        let linear=0, quadratic=0, power=0,quartetPower=0;
        for(let i=0;i<n;i++){
          const m=(1+((a>>i)&1))*(1+((b>>i)&1));
          linear+=m; quadratic+=m*m; power+=m**exponent; quartetPower+=m**output.quartetExponent;
        }
        const area=A[a]*B[b];
        output.assignments++;
        if(power>area**exponent) throw Error("area budget violated");
        if(quartetPower>area**output.quartetExponent) throw Error("quartet budget violated");
        output.verifiedQuartetBudget++;
        output.validBudget++; if(power===area**exponent) output.equality++;
        if(linear>area){output.linearFailures++;linearFailing=true;if(a===0&&b===0)output.unitLinearFailingGraphs++;}
        if(quadratic>area*area)output.quadraticFailures++;
      }
      if(linearFailing)output.linearFailingGraphs++;
    }
    result.push(output);
  }
  return result;
}

process.stdout.write(JSON.stringify(auditWeightedTemplates(), null, 2) + "\n");
