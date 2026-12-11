// Reproduce with node fourier_hollow_rigidity_audit.js
function audit(){
  function assert(x,msg){if(!x)throw Error(msg)}
  const mod=(a,n)=>((a%n)+n)%n;
  function prime(n){if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true}
  function pow(a,e,p){let r=1;for(;e>0;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;return r}
  function order(a,p){let r=1;for(let i=1;i<p;i++){r=r*a%p;if(r===1)return i}throw Error("order")}
  function pnorm(a,p){const t=a[a.length-1];return a.map(x=>mod(x-t,p))}
  function pmul(a,b,p){const n=a.length,c=Array(n).fill(0);for(let i=0;i<n;i++)if(a[i])for(let j=0;j<n;j++)if(b[j])c[(i+j)%n]+=a[i]*b[j];return pnorm(c,p)}
  function ppow(a,e,p){let r=Array(a.length).fill(0);r[0]=1;while(e>0n){if(e%2n)r=pmul(r,a,p);a=pmul(a,a,p);e/=2n}return r}
  function matrix(n,f){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)))}
  function mm(A,B,p=0){const n=A.length;return matrix(n,(i,j)=>{let v=0;for(let k=0;k<n;k++)v+=A[i][k]*B[k][j];return p?mod(v,p):v})}
  function eq(A,B){return JSON.stringify(A)===JSON.stringify(B)}
  function det(A){const a=A.map(r=>r.map(BigInt));let prev=1n,sgn=1n,n=a.length;for(let j=0;j<n-1;j++){let k=j;while(k<n&&a[k][j]===0n)k++;if(k===n)return 0n;if(k!==j){[a[k],a[j]]=[a[j],a[k]];sgn=-sgn}let d=a[j][j];for(let i=j+1;i<n;i++)for(let t=j+1;t<n;t++){let z=a[i][t]*d-a[i][j]*a[j][t];assert(z%prev===0n,"Bareiss exact");a[i][t]=z/prev}for(let i=j+1;i<n;i++)a[i][j]=0n;prev=d}return sgn*a[n-1][n-1]}
  const cases=[];
  for(const [n,T] of [[53,[0,2,29,33,45,48]],[79,[0,2,16,28,39,49]]]){
    const k=T.length,p=3,D=new Set();assert(prime(n)&&order(p,n)===n-1,"cyclotomic irreducibility");
    for(const a of T)for(const b of T)if(a!==b){const d=mod(a-b,n);assert(!D.has(d),"Sidon");D.add(d)}
    const st=[];for(let a=1;a<n;a++)if([...D].every(d=>D.has(a*d%n)))st.push(a);assert(eq(st,[1,n-1]),"stabilizer");
    const R=matrix(n,(i,j)=>+T.includes(mod(j-i,n))),Q=matrix(n,(i,j)=>+(mod(i+j,n)===0)),A=mm(R,Q),P=mm(matrix(n,(i,j)=>R[j][i]),R);
    assert(eq(mm(A,A),P),"reflection square");assert(eq(A,matrix(n,(i,j)=>A[j][i])),"symmetry");
    assert(A.every(r=>r.reduce((a,b)=>a+b,0)===k),"mark");assert(A.reduce((s,r,i)=>s+r[i],0)===k&&k%p===0,"trace");
    assert(P.every((r,i)=>r[i]===k&&r.reduce((a,b)=>a+b,0)===k*k&&r.every((x,j)=>i===j||x===0||x===1)),"Gram");
    const f=Array(n).fill(0);for(const a of T)f[a]=1;
    const lambda=pmul(f,f.map((_,i)=>f[mod(-i,n)]),p),q=3n**BigInt((n-1)/2);
    const normEuler=ppow(lambda,(q-1n)/2n,p),fEuler=ppow(f,(q*q-1n)/2n,p);
    assert(normEuler[0]===2&&normEuler.slice(1).every(x=>x===0),"norm nonsquare");
    assert(eq(normEuler,fEuler),"norm character");
    const values=new Set();for(let a=1;a<=(n-1)/2;a++){let v=Array(n).fill(0);lambda.forEach((x,i)=>v[i*a%n]=x);v=pnorm(v,p);assert(v.some(x=>x!==0),"zero primary collision");values.add(v.join(","))}
    assert(values.size===(n-1)/2,"all pairs distinct");
    const detR=det(R),detP=det(P);assert(detR!==0n&&detP===detR*detR,"positive definite determinant");
    const inv2=(n+1)/2,A2=matrix(n,(i,j)=>P[0][mod(2*(j-i),n)]%2);assert(eq(mm(A2,A2,2),P.map(r=>r.map(x=>x%2))),"F2 root");
    assert(A2.every((r,i)=>r[i]===0&&r.reduce((a,b)=>a+b,0)%2===0),"F2 hollow marked");
    cases.push({n,k,T,leave_degree:n-1-k*(k-1),ordered_differences:D.size,stabilizer:st,order_of_3:n-1,distinct_nonprincipal_pairs:values.size,norm_euler:2,detR:detR.toString(),detP:detP.toString(),reflection_trace_integer:k,marked_trace_mod3:0,hollow_marked_root_mod2:true,offsets:[0,1].filter(c=>(k+c+1)**2<=n&&n<(k+c+3)**2)});
  }
  let seed=552,rand=p=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p};
  let counts={cyclic_graphs:0,actual_C4_free:0,actual_nonzero_degree:0,synthetic_hollow_fourier:0,synthetic_pair_separated:0,synthetic_collision:0,offdiag_collision_support_checks:0,diagonal_perturbations:0};
  for(let n=3;n<=17;n+=2){
    for(let mask=0;mask<2**((n-1)/2);mask++){
      const S=[];for(let j=1;j<=(n-1)/2;j++)if(mask&(1<<(j-1)))S.push(j,n-j);
      const g=Array(n).fill(0);for(const a of S)for(const b of S)g[mod(a-b,n)]++;
      counts.cyclic_graphs++;
      if(g.slice(1).some(x=>x>1))continue;
      counts.actual_C4_free++;assert(S.length<=2,"actual Cayley four-cycle");
      if(S.length)counts.actual_nonzero_degree++;
    }
    let p=n+1;while(!prime(p)||((p-1)%n))p++;
    let z=2;while(pow(z,n,p)!==1||Array.from({length:n-1},(_,i)=>i+1).some(j=>pow(z,j,p)===1))z++;
    const F=matrix(n,(i,j)=>pow(z,i*j,p)),Fi=matrix(n,(i,j)=>pow(n,p-2,p)*pow(z,mod(-i*j,n),p)%p);
    for(let trial=0;trial<40;trial++){
      const eig=Array(n).fill(0);eig[0]=1;
      for(let i=1;i<=(n-1)/2;i++){const v=trial%2===0?i+1:rand(4)+1;eig[i]=eig[n-i]=v}
      const E=new Set(Array.from({length:n},(_,i)=>i).filter(i=>eig.some((x,j)=>x===eig[i]&&j!==i&&j!==mod(-i,n))));
      const support=new Set(E);for(const i of E)for(const j of E)if(i!==j)support.add(mod((i-j)*((n+1)/2),n));
      const C=matrix(n,()=>0);
      for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(eig[i]===eig[j]){let ni=mod(-j,n),nj=mod(-i,n);if(i*n+j<=ni*n+nj){let x=rand(p);C[i][j]=C[ni][nj]=x}}
      for(let d=0;d<n;d++){let s=0;for(let i=0;i<n;i++)s+=C[i][mod(i-d,n)];let i=mod(d*((n+1)/2),n),j=mod(-i,n);C[i][j]=mod(C[i][j]-s,p)}
      const A=mm(mm(F,C,p),Fi,p);assert(A.every((r,i)=>r[i]===0&&r.every((x,j)=>x===A[j][i])),"hollow symmetric");
      assert(eq(mm(mm(Fi,A,p),F,p),C),"Fourier inversion");
      counts.synthetic_hollow_fourier++;if(E.size)counts.synthetic_collision++;else counts.synthetic_pair_separated++;
      assert(support.size<=E.size*E.size,"collision count");
      for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j&&C[i][j]){assert(support.has(i)&&support.has(j),"collision support");counts.offdiag_collision_support_checks++}
      if(!E.size){C[1][n-1]=mod(C[1][n-1]+1,p);let B=mm(mm(F,C,p),Fi,p);assert(B.some((r,i)=>r[i]!==0),"nonhollow perturbation");counts.diagonal_perturbations++}
    }
  }
  return {scope:"Exact integer/modular tests, not a full Ramsey theorem. Synthetic Fourier matrices exercise coefficient and collision support identities, not actual large-degree graph realizations. No real numerical Fourier values used.",cases,counts};
}
const r=audit();if(JSON.stringify(r)!==JSON.stringify(audit()))throw Error('not deterministic');r.repeat_byte_identical=true;console.log(JSON.stringify(r,null,2));
