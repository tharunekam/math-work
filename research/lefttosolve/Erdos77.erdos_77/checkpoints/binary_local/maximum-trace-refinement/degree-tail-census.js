function checkDegreeTransfer() {
  const reports = [];
  function summary(n, label) {
    return {vertices:n, family:label, graphs:0, row_balances:0, tail_thresholds:0,
      sharp_ceiling_tests:0, nonzero_neighbor_deficits:0, eightfold_graphs:0,
      exact_tail_bounds:0, strict_tail_bounds:0, maximum_row_shortfall:0};
  }
  function audit(red, report) {
    const n=red.length,m=n-1,reds=[],blue=[],deg=[],b=[],M=[];
    for(let i=0;i<n;i++) {
      reds[i]=[];blue[i]=[];M[i]=new Uint16Array(n);
      for(let j=0;j<n;j++) if(i!==j)(red[i][j]?reds[i]:blue[i]).push(j);
      deg[i]=reds[i].length;b[i]=blue[i].length;
    }
    let D=0;
    for(let u=0;u<n;u++) for(const x of reds[u]) for(const v of blue[x]) {
      const value=++M[u][v];
      if(D<value) D=value;
    }
    report.graphs++;
    if(8*D<m) report.eightfold_graphs++;
    const maxBlue=Math.max(...b);
    for(let u=0;u<n;u++) {
      let Q=0;
      for(let v=0;v<n;v++) if(u!==v)Q+=D-M[u][v];
      if(M[u][u]!==0) throw Error('diagonal');
      const neighborBlue=reds[u].reduce((a,x)=>a+b[x],0);
      if(Q+neighborBlue!==m*D) throw Error('row balance');
      report.row_balances++;
      report.maximum_row_shortfall=Math.max(report.maximum_row_shortfall,Q);
      for(const beta of [maxBlue,maxBlue+1]) {
        const deficit=reds[u].reduce((a,x)=>a+beta-b[x],0);
        if(Q+deg[u]*beta!==m*D+deficit)throw Error('degree transfer');
        if(deficit>0)report.nonzero_neighbor_deficits++;
        const sharp=m*D<(beta+1)*Math.max(0,m-(beta+1));
        const histogram=Array(beta+1).fill(0);
        for(const x of reds[u])histogram[beta-b[x]]++;
        let high=deg[u];
        for(let t=0;t<=beta;t++) {
          high-=histogram[t];
          const upper=deg[u]*t+high*(beta-t);
          if(deficit>upper)throw Error('degree tail');
          if(deficit===upper) report.exact_tail_bounds++; else report.strict_tail_bounds++;
          report.tail_thresholds++;
          if(sharp){
            if(!(Q<m+upper))throw Error('rounded degree tail');
            report.sharp_ceiling_tests++;
          }
        }
      }
    }
  }
  for(let n=2;n<=6;n++) {
    const g=Array.from({length:n},()=>new Uint8Array(n)),edges=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    const report=summary(n,'all labelled simple graphs');
    for(let mask=0;mask<2**edges.length;mask++) {
      if(mask) {
        const [i,j]=edges[31-Math.clz32(mask&-mask)];
        g[i][j]^=1;g[j][i]^=1;
      }
      audit(g,report);
    }
    reports.push(report);
  }
  let state=0x94176510;
  function draw() { state=(Math.imul(1664525,state)+1013904223)>>>0;return state; }
  for(const n of [32,65,128,257]) {
    const report=summary(n,'64 seeded complements of sparse circular graphs');
    for(let sample=0;sample<64;sample++) {
      const g=Array.from({length:n},(_,i)=>Uint8Array.from({length:n},(_,j)=>Number(i!==j)));
      const radius=1+sample%5;
      for(let i=0;i<n;i++)for(let j=1;j<=radius;j++)if((draw()>>>24)<(60+(i%5)*31)) {
        const v=(i+j)%n;g[i][v]=0;g[v][i]=0;
      }
      audit(g,report);
    }
    reports.push(report);
  }
  return {verified:true, initial_uint32_seed:'0x94176510', reports};
}
if (require.main===module) console.log(JSON.stringify(checkDegreeTransfer(),null,2));
