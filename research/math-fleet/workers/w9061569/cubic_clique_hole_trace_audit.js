// Exact integer graph and rational-rank audit. Run with node; synthetic controls explicitly separated.
function audit() {
  const out={labeled_c4free:0,two_degree_graphs:0,irregular:0,with_high_isolates:0,closed_row_checks:0,marked_incidence_checks:0,balanced_support_checks:0,strict_balanced:0,restricted_classes:0,cross_block_checks:0,large_clique_checks:0,trace_energy_checks:0,rank_correction_checks:0,inertia_checks:0,projection_checks:0,strict_projection:0,true_twin_cores:0,size_d_supports:0,odd_boundary_checks:0,strict_odd_boundary:0,theta_budget_checks:0,full_clique_holes:0,repeated_hole_pairs:0,repeated_hole_checks:0,grid_boundary_controls:0,grid_strict_positive:0,coefficient_checks:0,integral_trace_profiles:0,modular_survivors:0,synthetic_projection_checks:0,near_band_graphs:0};
  const assert=(p,m)=>{if(!p)throw Error(m)};
  const sum=a=>a.reduce((s,x)=>s+x,0);
  const rng=n=>Array.from({length:n},(_,i)=>i);
  const mat=(n,m,f)=>rng(n).map(i=>rng(m).map(j=>f(i,j)));
  const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>sum(A[i].map((x,k)=>x*B[k][j])));
  const trace=A=>sum(A.map((r,i)=>r[i]));
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
  function rank(M) {
    if(!M.length||!M[0].length)return 0;
    let A=M.map(r=>r.map(BigInt)),r=0,n=A.length,m=A[0].length;
    for(let j=0;j<m&&r<n;j++){let p=r;while(p<n&&!A[p][j])p++;if(p===n)continue;[A[r],A[p]]=[A[p],A[r]];for(let i=r+1;i<n;i++)if(A[i][j]){let a=A[r][j],b=A[i][j];for(let k=j;k<m;k++)A[i][k]=a*A[i][k]-b*A[r][k];let g=0n;for(let k=j;k<m;k++)g=gcd(g,A[i][k]);if(g>1n)for(let k=j;k<m;k++)A[i][k]/=g;}r++}return r;
  }
  function inertia(M) {
    let A=M.map(r=>r.map(BigInt)),pos=0,neg=0,zero=0;
    while(A.length){
      let n=A.length,p=A.findIndex((r,i)=>r[i]!==0n);
      if(p<0){
        let i=-1,j=-1;outer:for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if(A[x][y]){i=x;j=y;break outer}
        if(i<0){zero+=n;break}
        // Congruence replacing e_i with e_i+e_j.
        const old=A.map(r=>r.slice());
        for(let k=0;k<n;k++)if(k!==i)A[i][k]=A[k][i]=old[i][k]+old[j][k];
        A[i][i]=old[i][i]+2n*old[i][j]+old[j][j];p=i;
      }
      [A[0],A[p]]=[A[p],A[0]];for(let r of A)[r[0],r[p]]=[r[p],r[0]];
      let a=A[0][0];if(a>0n)pos++;else neg++;
      let B=mat(n-1,n-1,(i,j)=>a*a*A[i+1][j+1]-a*A[i+1][0]*A[0][j+1]);
      let g=0n;for(let r of B)for(let x of r)g=gcd(g,x);
      if(g>1n)B=B.map(r=>r.map(x=>x/g));A=B;
    }
    return {pos,neg,zero};
  }
  function classesBy(Q,W){const m=new Map();for(let i of W){const key=W.map(j=>Q[i][j]).join("");if(!m.has(key))m.set(key,[]);m.get(key).push(i)}return [...m.values()]}
  function projection(Q,groups,synthetic=false) {
    let n=Q.length,U=groups.flat(),us=new Set(U),external=rng(n).filter(x=>!us.has(x));
    let rows=groups.flatMap(C=>C.slice(1).map(v=>[v,C[0]]));
    const P=rows.map(([v,w])=>external.map(x=>Q[v][x]-Q[w][x]));
    const p=rank(P);if(!synthetic)out.projection_checks++;else out.synthetic_projection_checks++;
    if(p)out.strict_projection++;
    assert(p<=inertia(Q).neg,"negative inertia cross bound");
    let J=[],r=0;for(let j=0;j<external.length&&r<p;j++){const q=rank(P.map(row=>[...J,j].map(x=>row[x])));if(q>r){J.push(j);r=q}}
    assert(r===p,"basis rank");
    let remain=groups.map(C=>C.filter(v=>J.every(j=>{let x=external[j],ones=sum(C.map(w=>Q[w][x]));return Q[v][x]===+(2*ones>C.length)})));
    let lost=U.length-remain.flat().length;
    let cap=sum(J.map(j=>sum(Q.map(row=>row[external[j]]))));
    assert(lost<=cap,"minority removal cap");
    for(let C of remain)for(let v of C)for(let w of C)assert(Q[v].every((a,i)=>a===Q[w][i]),"global twin upgrade");
    return remain;
  }
  function examine(A,tag) {
    const n=A.length, g=A.map(sum), d=Math.min(...g), D=Math.max(...g);
    const A2=mul(A,A);
    if(A2.some((row,i)=>row.some((v,j)=>i!==j&&v>1)))return false;
    if(tag==="labeled")out.labeled_c4free++;
    if(d<1||D>d+1)return true;
    out.two_degree_graphs++;if(D>d)out.irregular++;if(n===d*d+Math.floor(d/2)||n===d*d+Math.floor(d/2)+1)out.near_band_graphs++;
    let T=rng(n).filter(i=>g[i]===d),u=g.map(x=>x-d),t=u.map(x=>1-x),s=n-d*d;
    const Q=mat(n,n,(i,j)=>1+(i===j?d:0)-A2[i][j]),q=Q.map(sum),Q2=mul(Q,Q),AQ=mul(A,Q),X=mat(n,n,(i,j)=>(i===j?d:0)-A2[i][j]);
    assert(Q.every(r=>r.every(x=>x===0||x===1)),"binary Q");
    const Z=rng(n).filter(i=>g[i]===d+1&&q[i]===0),h=A.map(r=>sum(Z.map(z=>r[z])));
    for(let i of rng(n)){assert(q[i]===s+d*t[i]-sum(A[i].map((a,j)=>a*u[j])),"row ledger");out.closed_row_checks++;}
    const R=mat(n,n,(i,j)=>t[j]-AQ[i][j]);
    assert(R.every((r,i)=>r.every((v,j)=>v===R[j][i])),"symmetric R");
    let E=sum(rng(n).map(i=>sum(rng(n).map(j=>Q[i][j]*(q[i]+q[j]-2*Q2[i][j])))));
    const tr3=sum(rng(n).map(i=>sum(rng(n).map(j=>Q[i][j]*Q2[i][j]))));
    assert(E===2*sum(q.map(x=>x*x))-2*tr3,"exact row-difference trace");
    for(let c of [...new Set([0,1,d,d+1])]){
      let trK=trace(Q2)-c*T.length,trQK=tr3-c*trace(Q2),varq=sum(q.map((x,i)=>(x-c*t[i])**2));
      assert(E<=2*varq+2*c*Math.abs(trK)+2*Math.abs(trQK),"energy upper");out.trace_energy_checks++;
      if(n<=7){
        let X2=mul(X,X),K=mat(n,n,(i,j)=>Q2[i][j]-c*Q[i][j]),K0=mat(n,n,(i,j)=>X2[i][j]-c*X[i][j]);
        assert(rank(K)<=rank(K0)+2,"rank correction");out.rank_correction_checks++;
      }
    }
    if(n<=7){assert(inertia(Q).neg<=inertia(X).neg,"positive rank-one inertia");out.inertia_checks++;}
    if(!Z.length)return true;out.with_high_isolates++;
    for(let z of Z)for(let i of rng(n)){assert(sum(Q[i].map((x,j)=>x*A[j][z]))===t[i],"marked incidence");out.marked_incidence_checks++}
    for(let i of T)for(let j of T)if(i!==j){
      let diff=rng(n).filter(x=>Q[i][x]&&!Q[j][x]),other=sum(rng(n).map(x=>Q[j][x]&&!Q[i][x]?1:0));
      for(let x of diff){assert(other>=h[x],"balanced support injection");out.balanced_support_checks++;if(h[x]>0&&other===h[x])out.strict_balanced++}
    }
    const W=T.filter(v=>h[v]>=d/4);
    for(let v of W)for(let w of rng(n))if(Q[v][w])assert(t[w]===1,"high support exclusion");
    const C=classesBy(Q,W),qmax=Math.max(...q);
    let cross=0,marked=0;
    for(let i=0;i<C.length;i++){
      const S=C[i];out.restricted_classes++;
      for(let v of S)for(let w of S)assert(Q[v][w]===1,"clique extraction");
      assert(S.length*d<=n,"clique cap");
      for(let j=i+1;j<C.length;j++){
        let D=C[j],v=Q[S[0]][D[0]];
        for(let x of S)for(let y of D){assert(Q[x][y]===v,"cross complete");out.cross_block_checks++;if(v){cross+=2;assert(q[x]+q[y]-2*Q2[x][y]>=d/4,"cross separation")}}
      }
    }
    assert(cross*d<=4*E,"cross energy bound");
    const big=C.filter(S=>S.length>Math.floor(n/d)/2),U=big.flat(),B=T.filter(v=>!U.includes(v));
    for(let i=0;i<big.length;i++)for(let j=i+1;j<big.length;j++)assert(!Q[big[i][0]][big[j][0]],"large clique no cross");
    if(big.length){out.large_clique_checks+=big.length}
    const m=A.map((row,i)=>sum(row.map((a,j)=>a*Q[i][j])));
    for(let theta of [0,1,2,3]){
      let diag=rng(n).map(i=>t[i]-m[i]+theta*t[i]),ED=sum(diag.map(Math.abs));
      let lhs=(theta+1)*U.length-ED,mid=sum(U.map(v=>m[v])),rhs=U.length+(theta+1)*B.length+ED;
      assert(lhs<=mid&&mid<=rhs,"unmatched budget");out.theta_budget_checks++;
    }
    // Select a no-cross subset of restricted classes for a nonvacuous
    // projection test even on controls not at the Ramsey order.
    if(n<=35&&C.length){
      let chosen=[];for(let S of C)if(chosen.every(D=>Q[D[0]][S[0]]===0))chosen.push(S);
      if(chosen.some(S=>S.length>1))projection(Q,chosen);
    }
    // Exact global twins and the finite odd-support parity conclusion.
    let M=new Map();for(let i of W){let k=Q[i].join("");if(!M.has(k))M.set(k,[]);M.get(k).push(i)}
    let full=[];
    for(let S of M.values()){
      out.true_twin_cores++;
      let Hsupp=rng(n).filter(j=>Q[S[0]][j]);
      if(Hsupp.length===d){
        out.size_d_supports++;
        if(d%2===1&&S.length>d/2){
          assert(S.every(v=>m[v]===1),"core unmatched degree one");
          const border=Hsupp.filter(x=>!S.includes(x));
          let crossM=sum(Hsupp.map(v=>sum(rng(n).filter(w=>!Hsupp.includes(w)).map(w=>A[v][w]*Q[v][w]))));
          assert(border.length>0&&crossM%2===1,"odd support boundary");
          out.odd_boundary_checks++;if(crossM>0)out.strict_odd_boundary++;
        }
        if(Hsupp.every(x=>Hsupp.every(y=>Q[x][y]))){
          let holes=rng(n).filter(x=>!Hsupp.some(v=>A[x][v]));
          assert(holes.length===s,"full clique hole size");
          assert(holes.every(x=>t[x]===1),"full clique holes low");
          assert(rng(n).every(x=>R[x][S[0]]===+holes.includes(x)),"hole column");
          out.full_clique_holes++;
          full.push({core:S,support:Hsupp,holes,boundary:Hsupp.filter(x=>!S.includes(x))});
        }
      }
    }
    for(let i=0;i<full.length;i++)for(let j=i+1;j<full.length;j++){
      let C=full[i],D=full[j];if(C.support.some(x=>D.support.includes(x))||C.holes.join(",")!==D.holes.join(","))continue;
      out.repeated_hole_pairs++;
      for(let x of C.holes){let z=rng(n).filter(y=>Q[x][y]&&!C.holes.includes(y));assert(z.length<=C.boundary.length*D.boundary.length,"repeated hole injection");out.repeated_hole_checks++}
    }
    return true;
  }
  function decode(s){const n=s.charCodeAt(1)-63,w=Math.ceil(Math.log2(n)),bits=[...s.slice(2)].map(c=>(c.charCodeAt(0)-63).toString(2).padStart(6,"0")).join("");let v=0,A=mat(n,n,()=>0);for(let p=0;p+w<bits.length;p+=w+1){v+=+bits[p];let x=parseInt(bits.slice(p+1,p+w+1),2);if(Math.max(x,v)>=n)break;if(x>v)v=x;else if(x<v)A[x][v]=A[v][x]=1}return A}
  function polarity(q){let pts=[];for(let x=0;x<q;x++)for(let y=0;y<q;y++)pts.push([1,x,y]);for(let x=0;x<q;x++)pts.push([0,1,x]);pts.push([0,0,1]);return mat(pts.length,pts.length,(i,j)=>+(i!==j&&(pts[i][0]*pts[j][2]+pts[i][2]*pts[j][0]-2*pts[i][1]*pts[j][1])%q===0))}
  for(let n=2;n<=6;n++){
    let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let mask=0;mask<2**edges.length;mask++){let A=mat(n,n,()=>0);for(let k=0;k<edges.length;k++)if(mask>>k&1){let [i,j]=edges[k];A[i][j]=A[j][i]=1}examine(A,"labeled")}
  }
  for(let str of [":K`?KGBbKlArLGyIFcXV",":]__@_bbC`CaD`EdFG_BeFIiJaCKgHKLbGfJNaLN_MOcEQhIPR`DKdPQTkNRT`OSTeJPUaFRVbMWXYcLOW_HVX["])assert(examine(decode(str),"archived shifted control"),"archived control C4");
  for(let q of [3,5,7,11]){
    let A=polarity(q);assert(examine(A,"polarity"),"polarity C4");let g=A.map(sum),done=false;
    for(let i=0;i<A.length&&!done;i++)for(let j=i+1;j<A.length&&!done;j++)if(A[i][j]&&g[i]===q+1&&g[j]===q+1){A[i][j]=A[j][i]=0;assert(examine(A,"edge-deleted polarity"),"deleted C4");done=true}
  }
  // Genuine C4-free grid incidence graphs give equality in the two-boundary
  // injection. They are controls for that finite lemma, not for the entire
  // nearest-band or spectral hypothesis.
  for(let a=2;a<=10;a++){
    let n=2*a+a*a,A=mat(n,n,()=>0);
    for(let i=0;i<a;i++)for(let j=0;j<a;j++){let x=2*a+i*a+j;A[x][i]=A[i][x]=A[x][a+j]=A[a+j][x]=1}
    let A2=mul(A,A);assert(A2.every((r,i)=>r.every((v,j)=>i===j||v<=1)),"grid C4");
    for(let b=1;b<a;b++)for(let c=1;c<a;c++){
      let B=rng(b),C=rng(c).map(x=>a+x),H=rng(2*a),V=rng(n).filter(x=>x>=2*a&&B.some(y=>A[x][y])&&C.some(y=>A[x][y]));
      let keys=new Set();for(let x of V){let y=B.find(y=>A[x][y]),z=C.find(z=>A[x][z]);keys.add(y+","+z)}
      assert(V.length===b*c&&keys.size===V.length,"strict boundary injection grid");
      out.grid_boundary_controls++;out.grid_strict_positive++;
    }
  }
  // Synthetic partial incidence blocks, with no claim of graph realization.
  for(let n=3;n<=8;n++){
    for(let m=1;m<=4;m++){
      let Q=mat(n+m,n+m,(i,j)=>i<n&&j<n?1:0);
      for(let i=0;i<n;i++)for(let j=n;j<n+m;j++)Q[i][j]=Q[j][i]=+((i*7+j*3+i*j)%5<2);
      projection(Q,[rng(n)],true);
    }
  }
  // All quotient arithmetic uses exact BigInt numerator/denominator.
  for(let T=1;T<=8;T++){
    let B=BigInt(T*T),m=BigInt(100+T*20),d=m*m;
    assert(d-B>2n*BigInt(T+3)*B,"large quotient test");
    for(let b=0;b<=T;b++)for(let h=0;h<=T*T;h++)for(let l=h;l<=T*T;l++)for(let e=0;e<=T*T;e+=Math.max(1,Math.floor(T*T/7))){
      let hh=BigInt(h),ll=BigInt(l),ee=BigInt(e),bb=BigInt(b),den=d-hh,num=ll+ee-bb*hh;
      assert(num<den&&num>-den,"strict trace rounding");
      if(num%den===0n){assert(num===0n,"integral trace exact");out.integral_trace_profiles++;if((d+bb)%m===0n){assert(bb===0n&&ll===0n&&ee===0n,"modular exact");out.modular_survivors++}}
      out.coefficient_checks++;
    }
  }
  return out;
}
console.log(JSON.stringify(audit(),null,2));
