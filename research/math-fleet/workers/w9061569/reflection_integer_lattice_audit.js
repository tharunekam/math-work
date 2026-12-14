function runAudit(){
  const Q=600, Q2=Q*Q;
  const result={integral_paths:0,nonintegral_paths:0,mixed_multisets:0,sharp_integral_planes:0,sharp_integral_debits:0,actual_graphs:0,irregular_graphs:0,actual_graphs_nonempty_integral_selection:0,actual_graph_plane_checks:0,actual_graph_integral_spectra:0,raw_fourth_graph_checks:0};
  const fail=(x)=>{throw Error(JSON.stringify(x));};
  function counts(xs){
    let a=new Map();
    for(const x of xs)a.set(x,(a.get(x)||0)+1);
    let out=[];
    for(const c of [0,-Q]){
      let matched=0;
      for(const [x,m] of a){
        if(x===c-x)fail(["fixedpoint",x]);
        matched+=Math.min(m,a.get(c-x)||0);
      }
      out.push(xs.length-matched);
    }
    return out;
  }
  function check(xs,h,kind){
    if(!xs.every(x=>Number.isSafeInteger(x)&&Math.abs(x)>Q))fail(["range",xs]);
    const [s,t]=counts(xs),n=xs.length,b=xs.filter(x=>x%Q===0).length;
    const r=Math.min(h%Q,Q-h%Q),k=Math.min(4*r*r,4*(Q/2-r)**2);
    const E=4*xs.reduce((acc,x)=>acc+(Math.abs(x)-h)**2,0);
    const base=Q2*(4*n-4*s-6*t);
    if(E<base+k*b)fail(["debit",xs,h,E,base+k*b]);
    if(b===n){
      const plane=(4*Q2+4*r*r)*n-4*Q2*s-(4*Q2+8*r*Q)*t;
      if(E<plane)fail(["plane",xs,h,E,plane]);
      if(kind==="integral"){result.sharp_integral_planes+=+(E===plane);result.sharp_integral_debits+=+(E===base+k*b);}
    }
    if(kind==="integral")result.integral_paths++;
    if(kind==="nonintegral")result.nonintegral_paths++;
    if(kind==="mixed")result.mixed_multisets++;
    if(kind==="graph")result.actual_graph_plane_checks++;
  }
  function path(x,n,first){
    let out=[x];
    for(let i=0;i<n-1;i++)out.push(-out[i]-((i+first)%2)*Q);
    return out;
  }
  for(let r=0;r<=Q/2;r+=5){
    for(let n=1;n<=24;n++){
      for(let c=0;c<2;c++){
        for(let sign of [-1,1]){
          for(let shift of [-7,-3,-1,0,1,3,7]){
            const xs=path(sign*(100+shift)*Q,n,c);
            for(let orientation of [-1,1]){
              const h=100*Q+orientation*r;
              check(xs,h,"integral");
              const ys=path(sign*(100-shift)*Q+Q/3,25-n,1-c);
              check(ys,h,"nonintegral");
              check(xs.concat(ys),h,"mixed");
            }
          }
        }
      }
    }
  }
  function charpoly(A){
    const n=A.length,B=A.map(row=>row.map(BigInt));
    let M=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
    const traces=[0n];
    for(let k=1;k<=n;k++){
      M=M.map(row=>B[0].map((_,j)=>row.reduce((s,v,i)=>s+v*B[i][j],0n)));
      traces.push(M.reduce((s,row,i)=>s+row[i],0n));
    }
    const c=[1n];
    for(let k=1;k<=n;k++){
      let x=0n;
      for(let i=1;i<=k;i++)x-=c[k-i]*traces[i];
      if(x%BigInt(k))fail(["newton",n,k]);c.push(x/BigInt(k));
    }
    return [c,traces];
  }
  function intRoots(poly,D){
    let c=poly.slice(),roots=[];
    for(let a=-D;a<=D;a++){
      let b=BigInt(a);
      while(c.length>1){
        let q=[c[0]];
        for(let i=1;i<c.length-1;i++)q.push(c[i]+b*q[i-1]);
        if(c[c.length-1]+b*q[q.length-1])break;
        roots.push(a);c=q;
      }
    }
    return roots;
  }
  function graph(A){
    const n=A.length,deg=A.map(row=>row.reduce((a,b)=>a+b,0)),d=Math.min(...deg),D=Math.max(...deg);
    if(d===0)return;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      let co=A[i].reduce((s,x,k)=>s+x*A[j][k],0);
      if(co>1)return;
    }
    result.actual_graphs++;
    result.irregular_graphs+=+(d!==D);
    const [c,tr]=charpoly(A);
    if(n>=4){
      const t=deg.reduce((s,x)=>s+2*x*x-x,0);
      if(tr[4]!==BigInt(t))fail(["fourth",n,d,D]);
      result.raw_fourth_graph_checks++;
    }
    const roots=intRoots(c,D);
    result.actual_graph_integral_spectra+=+(roots.length===n);
    const xs=roots.filter(x=>Math.abs(x)>1).map(x=>x*Q);
    result.actual_graphs_nonempty_integral_selection+=+(xs.length>0);
    for(let h of [2*Q,2*Q+Q/4,2*Q+Q/2,3*Q+Q/3,4*Q])check(xs,h,"graph");
  }
  for(let n=2;n<=6;n++){
    let e=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);
    for(let mask=0;mask<(1<<e.length);mask++){
      let A=Array.from({length:n},()=>Array(n).fill(0));
      for(let k=0;k<e.length;k++)if(mask&(1<<k)){let [i,j]=e[k];A[i][j]=A[j][i]=1;}
      graph(A);
    }
  }
  function made(n,edges){let A=Array.from({length:n},()=>Array(n).fill(0));for(let [i,j] of edges)A[i][j]=A[j][i]=1;graph(A);}
  for(let n=5;n<=12;n++)made(n,Array.from({length:n},(_,i)=>[i,(i+1)%n]));
  for(let n=7;n<=13;n++)made(n,Array.from({length:n-1},(_,i)=>[0,i+1]));
  for(let k=2;k<=6;k++){let e=[];for(let i=0;i<k;i++)e.push([0,2*i+1],[0,2*i+2],[2*i+1,2*i+2]);made(2*k+1,e);}
  let pe=[];for(let i=0;i<5;i++)pe.push([i,(i+1)%5],[i,i+5],[i+5,(i+2)%5+5]);made(10,pe);
  result.all_passed=true;
  return result;
}
const a=runAudit(),b=runAudit(); if(JSON.stringify(a)!==JSON.stringify(b))throw Error('nondeterministic output'); console.log(JSON.stringify(a,null,2));
