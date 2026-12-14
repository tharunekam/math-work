function reflectionTriangleAudit(){
  const L=12,h=1200; const out={synthetic_multisets:0,path_components:0,bad_path_checks:0,strict_signed:0,integral_graph_spectra:0,labelled_c4_free_graphs:0,irregular_graphs:0,triangle_ledgers:0,fourth_ledgers:0};
  function check(xs,H,actual=false){
    const loc=new Map();xs.forEach((x,i)=>{if(!loc.has(x))loc.set(x,[]);loc.get(x).push(i)});
    const adj=xs.map(()=>[]);let S=[xs.length,xs.length];
    for(let c=0;c<2;c++)for(const [x,ids] of loc){let y=-c*L-x;if(x<y&&loc.has(y)){const js=loc.get(y);for(let k=0;k<Math.min(ids.length,js.length);k++){let i=ids[k],j=js[k];adj[i].push([j,c]);adj[j].push([i,c]);S[c]-=2;}}}
    function assert(b){if(!b)throw Error("audit assertion")}
    let seen=new Set(),Dsum=0,Zsum=0,bad=0;
    for(let i=0;i<xs.length;i++)if(!seen.has(i)){
      let q=[i],n=0,e=[0,0],E=0,Z=0;seen.add(i);
      while(q.length){let u=q.pop(),x=xs[u],d=Math.abs(x)-H;n++;E+=4*d*d;Z+=Math.sign(x)*d*L;for(const [v,c] of adj[u]){e[c]++;if(!seen.has(v)){seen.add(v);q.push(v)}}}
      assert(e[0]+e[1]===2*(n-1));
      const s=[n-e[0],n-e[1]],D=E+(-4*n+4*s[0]+6*s[1])*L*L;
      assert(Math.abs(Z+s[0]*L*L)<=D);
      if(n!==4){assert(2*n*L*L<=9*D);bad+=n;out.bad_path_checks++;}
      if(Math.abs(Z+s[0]*L*L)<D)out.strict_signed++;
      Dsum+=D;Zsum+=Z;out.path_components++;
    }
    assert(Math.abs(Zsum+S[0]*L*L)<=Dsum);
    assert(2*bad*L*L<=9*Dsum);
    if(actual)out.integral_graph_spectra++;else out.synthetic_multisets++;
  }
  for(let n=1;n<=48;n++)for(let a=-48;a<=48;a++)for(let c=0;c<2;c++)for(let sign of [-1,1]){
    let x=sign*(h+a),v=[x],col=c;for(let k=1;k<n;k++){x=-col*L-x;v.push(x);col=1-col;}
    check(v,h);
  }
  let r=552;function rng(m){r=(Math.imul(r,1664525)+1013904223)>>>0;return r%m;}
  for(let it=0;it<1000;it++){let v=[];for(let k=0,lim=1+rng(10);k<lim;k++){let x=(rng(2)?1:-1)*(h+rng(97)-48),c=rng(2);v.push(x);for(let j=1,lim2=1+rng(16);j<lim2;j++){x=-c*L-x;v.push(x);c=1-c}}check(v,h)}
  // Actual disjoint unions of stars K_(1,r^2) (spectrum ±r, zeros) and triangles.
  // Delete all eigenvalues with magnitude <=1; these are finite controls, not Ramsey witnesses.
  for(let a=2;a<=8;a++)for(let b=2;b<=8;b++)for(let t=0;t<=5;t++)for(let H=2;H<=8;H++){
    let v=[a*L,-a*L,b*L,-b*L,...Array(t).fill(2*L)];check(v,H*L,true);
  }
  // Exact adjacency traces on every labelled simple C4-free graph of orders 2..5,
  // retaining positive minimum degree. Counts are labelled, not isomorphism classes.
  for(let n=2;n<=5;n++){
    let ed=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ed.push([i,j]);
    for(let m=0;m<2**ed.length;m++){let A=Array.from({length:n},()=>Array(n).fill(0));ed.forEach(([i,j],k)=>{if(m&(1<<k))A[i][j]=A[j][i]=1});
      let g=A.map(row=>row.reduce((a,b)=>a+b,0));if(Math.min(...g)===0)continue;
      let B=A.map((row,i)=>A.map((_,j)=>row.reduce((s,x,k)=>s+x*A[k][j],0)));
      if(B.some((row,i)=>row.some((x,j)=>i!==j&&x>1)))continue;
      let tr3=0,tr4=0,triangleEdges=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++){tr3+=A[i][j]*B[i][j];tr4+=B[i][j]**2;if(A[i][j]&&B[i][j])triangleEdges++;}
      if(tr3!==triangleEdges||tr4!==g.reduce((s,x)=>s+2*x*x-x,0))throw Error("graph ledger");
      out.labelled_c4_free_graphs++;if(Math.min(...g)!==Math.max(...g))out.irregular_graphs++;
      out.triangle_ledgers++;out.fourth_ledgers++;
    }
  }
  return out;
}
console.log(JSON.stringify(reflectionTriangleAudit(), null, 2));
