function checkRatioSlack() {
  const reports = [];
  function summary(n, label) {
    return {vertices:n,family:label,graphs:0,eightfold_graphs:0,admissible_degree_ceilings:0,exact_balance_equalities:0,strict_quantile_certificates:0,zero_budget_examples:0};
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
    if(D===0)return;
    const Q=M.map((row,u)=>row.reduce((s,e,v)=>s+(u===v?0:D-e),0));
    const totalQ=Q.reduce((s,q)=>s+q,0);
    const prod=deg.reduce((s,d,u)=>s+d*b[u],0);
    if(totalQ+prod!==n*m*D)throw Error('unweighted mixed incidence');
    const qmin=Math.ceil(Math.max(...deg,...b)/D);
    for(const q of [qmin,qmin+1]) {
      report.admissible_degree_ceilings++;
      const E=deg.reduce((s,d,u)=>s+(q*D-d)*(q*D-b[u]),0),S=q*q*D-(q-1)*m;
      if(totalQ+E!==n*D*S)throw Error('exact ratio slack');
      report.exact_balance_equalities++;
      if(S===0)report.zero_budget_examples++;
      for(const J of [1,2,3,4,8])for(const K of new Set([0,...Q.map(x=>Math.max(0,x-1)),...Q])) {
        const low=Q.reduce((s,x)=>s+(x<=K),0);
        if(J*low<n) {
          if(!((J-1)*(K+1)<J*D*S))throw Error('strict tail ratio');
          report.strict_quantile_certificates++;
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
if (require.main===module) console.log(JSON.stringify(checkRatioSlack(),null,2));
