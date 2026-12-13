function audit(){
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  const mat=(n)=>Array.from({length:n},()=>Array(n).fill(0));
  const mul=(A,B)=>A.map((r)=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
  const tr=A=>A.reduce((s,r,i)=>s+r[i],0);
  const sum=v=>v.reduce((s,x)=>s+x,0);
  const dot=(u,v)=>sum(u.map((x,i)=>x*v[i]));
  const mv=(A,v)=>A.map(r=>dot(r,v));
  const report={graphs:0,irregular:0,two_degree:0,nonzero_closed_leave_fifth:0,nearest_order_controls:0,trace_identity_checks:0,scalar_pair_checks:0,principal_coefficient_checks:0,scalar_profiles:0,exact_moment_profiles:0,triangle_rejections:0,fifth_rejections:0,marked_controls:[]};
  function check(A,mark){
    const n=A.length,A2=mul(A,A);
    if(A2.some((r,i)=>r.some((z,j)=>i!==j&&z>1)))return;
    const g=A.map(sum),d=Math.min(...g),D=Math.max(...g);
    report.graphs++; if(d!==D)report.irregular++;
    if(D>d+1)return;
    report.two_degree++;
    const u=g.map(x=>x-d),h=sum(u);
    const Q=A2.map((r,i)=>r.map((z,j)=>1+(i===j?d:0)-z));
    assert(Q.every(r=>r.every(x=>x===0||x===1)),"binary");
    const Q2=mul(Q,Q),fifth=tr(mul(A,Q2));
    const R=A2.map((r,i)=>r.map((z,j)=>z-(i===j?d:0)));
    const lhs=tr(mul(A,mul(R,R)))-2*(dot(g,mv(A,g))-d*sum(g))+n*sum(g);
    assert(lhs===fifth&&fifth>=0,"fifth");
    assert(dot(g,mv(A,g))===d*d*sum(g)+2*d*(d*h+h)+dot(u,mv(A,u)),"row expansion");
    assert(tr(A2)===n*d+h,"second");
    assert(tr(mul(A2,A2))===n*(2*d*d-d)+(4*d+1)*h,"fourth");
    assert(tr(mul(A,A2))<=sum(g),"triangle");
    const s=n-d*d;
    for(let i=0;i<n;i++) if(u[i]===1){
      const ell=sum(Q[i]);
      assert(ell===s-dot(A[i],u),"high row");
    }
    report.trace_identity_checks++;
    if(fifth>0)report.nonzero_closed_leave_fifth++;
    if(n===d*d+Math.floor(d/2)||n===d*d+Math.floor(d/2)+1)report.nearest_order_controls++;
    if(mark)report.marked_controls.push({name:mark,n,d,h,fifth,edges:A.flatMap((r,i)=>r.flatMap((v,j)=>v&&i<j?[[i,j]]:[]))});
  }
  for(let n=2;n<=6;n++){
    const edges=[]; for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let mask=0;mask<2**edges.length;mask++){
      const A=mat(n);edges.forEach(([i,j],k)=>{if((mask>>k)&1)A[i][j]=A[j][i]=1});check(A);
    }
  }
  for(const [n,edges,name] of [[6,[[0,1],[0,2],[0,3],[1,2],[3,4],[3,5],[4,5]],"two triangles joined by an edge: (X+1)^2 (X^2-2X-1)(X^2-3)"],[6,[[0,1],[2,3],[3,4],[4,5]],"K2 union P4: (X^2-1)(X^2-X-1)(X^2+X-1)"]]){
    const A=mat(n);for(const [i,j] of edges)A[i][j]=A[j][i]=1;check(A,name);
  }
  for(let t=-20n;t<=20n;t++)for(let p=-25n;p<=25n;p++){
    let W=[2n,t];for(let i=2;i<=5;i++)W.push(t*W[i-1]-p*W[i-2]);
    assert(2n*W[3]===3n*t*W[2]-t**3n,"pair third");
    assert(2n*W[4]===W[2]**2n+2n*t*t*W[2]-t**4n,"pair fourth");
    assert(4n*W[5]===5n*t*W[2]**2n-t**5n,"pair fifth");report.scalar_pair_checks++;
  }
  // Coefficient equality multiplied by 4 q^2, alpha=p/q and x=i/2.
  for(let q=1n;q<=30n;q++)for(let p=0n;2n*p<=q;p++)for(let i=-3n;i<=3n;i++){
    const lhs=20n*p*p-4n*p*q+4n*q*q-2n*(2n*i*q*q+14n*p*q+4n*p*p)+2n*(2n*q*q+4n*p*q)+(q*q+4n*i*q*q+4n*p*q);
    assert(lhs===12n*p*p-20n*p*q+9n*q*q,"principal coeff");report.principal_coefficient_checks++;
  }
  for(let a=1n;a<=20n;a++)for(let B=-12n;B<=12n;B++)for(let q=1n;q<=40n;q++)for(let p=0n;2n*p<=q;p++){
    const Y=2n*q-a*((1n+B)*q-p);report.scalar_profiles++;
    if(Y<0n||Y*Y!==(4n-a*(1n+4n*B))*q*q)continue;
    report.exact_moment_profiles++;
    if(4n*p>q+3n*Y){report.triangle_rejections++;continue;}
    const F=12n*p*p-20n*p*q+5n*q*q+12n*Y*q-5n*Y*Y;
    assert(F<0n,"unexcluded scalar profile");report.fifth_rejections++;
  }
  assert(report.triangle_rejections>0&&report.fifth_rejections>0&&report.nonzero_closed_leave_fifth>0,"strict positive controls");
  return report;
}
console.log(JSON.stringify(audit(),null,2));
