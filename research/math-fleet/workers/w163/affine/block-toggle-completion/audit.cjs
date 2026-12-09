function audit(){
  const stats={scalarCompletions:0,blockCompletions:0,positiveCut:0,nonemptyResidual:0,schurEntries:0,symmetricCorrections:0,cutDefectChecks:0,nearFullCodes:0,separatorChecks:0,commonLagrangians:0,residualIsotropy:0,starCentralityChecks:0};
  let seed=0x13a7dd21;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const chk=(b,msg)=>{if(!b)throw Error(msg)};
  const zeros=(m,n)=>Array.from({length:m},()=>Array(n).fill(0));
  const copy=A=>A.map(r=>r.slice());
  const ix=n=>Array.from({length:n},(_,i)=>i);
  const sub=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
  const tr=A=>A.length?ix(A[0].length).map(j=>A.map(r=>r[j])):[];
  const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v^B[i][j]));
  const mul=(A,B)=>A.map(r=>ix(B.length?B[0].length:0).map(j=>r.reduce((v,x,i)=>v^(x&B[i][j]),0)));
  const rank=A=>{const a=copy(A);let r=0;const n=a.length?a[0].length:0;for(let j=0;j<n&&r<a.length;j++){let p=r;while(p<a.length&&!a[p][j])p++;if(p===a.length)continue;[a[r],a[p]]=[a[p],a[r]];for(let i=r+1;i<a.length;i++)if(a[i][j])for(let k=j;k<n;k++)a[i][k]^=a[r][k];r++}return r};
  const inv=A=>{const n=A.length;const a=A.map((r,i)=>[...r,...ix(n).map(j=>+(i===j))]);for(let j=0;j<n;j++){let p=j;while(p<n&&!a[p][j])p++;chk(p<n,"singular pivot");[a[j],a[p]]=[a[p],a[j]];for(let i=0;i<n;i++)if(i!==j&&a[i][j])for(let k=0;k<2*n;k++)a[i][k]^=a[j][k]}return a.map(r=>r.slice(n))};
  const labels=sizes=>sizes.flatMap((n,i)=>Array(n).fill(i));
  const part=(lab,mask,bit)=>ix(lab.length).filter(i=>((mask>>lab[i])&1)===bit);
  const maxcut=(A,lab,b)=>{let k=0,mask=0;for(let s=0;s<(1<<b);s++){const r=rank(sub(A,part(lab,s,0),part(lab,s,1)));if(r>k){k=r;mask=s}}return {k,mask}};
  const symmetric=(n,alt=false)=>{const A=zeros(n,n);for(let i=0;i<n;i++)for(let j=i+(alt?1:0);j<n;j++)A[i][j]=A[j][i]=rnd(2);return A};
  const corr=D=>{const r=rank(D),n=D.length;let Q=copy(D),N=zeros(n,n);for(;;){let p=-1,q=-1;for(let i=0;i<n&&p<0;i++)for(let j=i+1;j<n;j++)if(Q[i][j]){p=i;q=j;break}if(p<0)break;const u=Q.map(a=>a[p]),v=Q.map(a=>a[q]);const R=u.map(x=>v.map(y=>x&y));N=add(N,R);Q=add(Q,add(R,tr(R)))}chk(rank(Q)===0&&rank(add(add(N,tr(N)),D))===0&&2*rank(N)<=r,"symmetric correction");stats.symmetricCorrections++;return N};
  function complete(A,sizes){
    const lab=labels(sizes),b=sizes.length,n=lab.length,{k,mask}=maxcut(A,lab,b);
    if(k===0){for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(lab[i]!==lab[j])chk(!A[i][j],"zero cut");return {C:zeros(n,n),k}}
    stats.positiveCut++;
    const I=part(lab,mask,0),J=part(lab,mask,1),R=[],S=[];
    for(const i of I)if(rank(sub(A,[...R,i],J))>R.length)R.push(i);
    for(const j of J)if(rank(sub(A,R,[...S,j]))>S.length)S.push(j);
    chk(R.length===k&&S.length===k,"pivot size");const anchor=new Set([...R,...S].map(i=>lab[i]));
    const H=ix(n).filter(i=>anchor.has(lab[i])),K=ix(n).filter(i=>!anchor.has(lab[i]));
    const C=A.map((r,i)=>r.map((x,j)=>lab[i]===lab[j]?0:x));
    chk(anchor.size<=2*k,"anchor count");
    chk(rank(sub(C,H,H))<=2*k*Math.min(k,Math.max(...sizes)),"anchor budget");
    chk(rank(sub(C,H,K))<=k,"cross budget");
    if(K.length){stats.nonemptyResidual++;const L=mul(mul(sub(A,K,S),inv(sub(A,R,S))),sub(A,R,K));chk(rank(L)<=k,"Schur rank");
      for(let i=0;i<K.length;i++)for(let j=0;j<K.length;j++)if(lab[K[i]]!==lab[K[j]]){chk(L[i][j]===A[K[i]][K[j]],"off-block Schur");stats.schurEntries++}
      const D=add(L,tr(L)),N=zeros(K.length,K.length);
      for(let z=0;z<b;z++){const T=ix(K.length).filter(i=>lab[K[i]]===z);if(T.length){const B=corr(sub(D,T,T));for(let i=0;i<T.length;i++)for(let j=0;j<T.length;j++)N[T[i]][T[j]]=B[i][j]}}
      chk(rank(add(add(N,tr(N)),D))===0&&rank(N)<=k,"global correction");
      const U=add(L,N);chk(rank(U)<=2*k,"residual budget");
      for(let i=0;i<K.length;i++)for(let j=0;j<K.length;j++)C[K[i]][K[j]]=U[i][j];
    }
    chk(rank(add(C,tr(C)))===0,"completion symmetry");
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(lab[i]!==lab[j])chk(A[i][j]===C[i][j],"completion changed data");
    chk(rank(C)<=2*k*Math.min(k,Math.max(...sizes))+4*k,"completion rank bound");return {C,k};
  }
  for(let n=1;n<=5;n++){const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);for(let e=0;e<(1<<pairs.length);e++){const A=zeros(n,n);pairs.forEach(([i,j],z)=>A[i][j]=A[j][i]=(e>>z)&1);complete(A,Array(n).fill(1));stats.scalarCompletions++}}
  for(let z=0;z<450;z++){const b=2+rnd(6),sizes=ix(b).map(()=>1+rnd(4)),n=sizes.reduce((a,b)=>a+b,0);let A=symmetric(n);if(z%3===0){const U=ix(n).map(()=>ix(1+rnd(1)).map(()=>rnd(2))); // rank-one matrix plus arbitrary block diagonals
      A=mul(U,tr(U));const lab=labels(sizes);for(let i=0;i<n;i++)for(let j=i;j<n;j++)if(lab[i]===lab[j])A[i][j]=A[j][i]=rnd(2)}
    complete(A,sizes);stats.blockCompletions++}
  const symp=n=>ix(n).map(i=>ix(n).map(j=>+(j===(i^1))));
  const bits=(v,n)=>ix(n).map(i=>(v>>i)&1);
  const bform=(A,v,w)=>{let z=0;for(let i=0;i<v.length;i++)if(v[i])for(let j=0;j<w.length;j++)z^=A[i][j]&w[j];return z};
  function iso(forms,n,target){
    const rec=(L,start)=>{if(L.length===target)return L;for(let v=start;v<(1<<n);v++){const a=bits(v,n);if(rank([...L,a])!==L.length+1)continue;if(forms.some(A=>bform(A,a,a)||L.some(w=>bform(A,a,w))))continue;const t=rec([...L,a],v+1);if(t)return t}return null};
    return rec([],1);
  }
  function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
  function toggleMask(chars,x){return chars.reduce((s,c,i)=>s|(parity(c&x)<<i),0)}
  for(let z=0;z<160;z++){
    const r=1+rnd(4),basis=ix(r).map(i=>1<<i),pool=ix(1<<r).filter(x=>!basis.includes(x));const d=rnd(Math.min(4,pool.length)+1);const chars=basis.slice();for(let j=0;j<d;j++)chars.push(pool.splice(rnd(pool.length),1)[0]);
    const b=chars.length,sizes=ix(b).map(()=>2*(1+rnd(2))),lab=labels(sizes),n=lab.length,M=symp(n),A=symmetric(n,true),P=mul(M,A);
    const F=add(mul(P,P),P),code=ix(1<<r).map(x=>toggleMask(chars,x)),fr=[];let codeK=0;
    for(const m of code){const E=ix(n).map(i=>ix(n).map(j=>+(i===j)*((m>>lab[i])&1))),Q=add(P,E),G=add(mul(Q,Q),Q),B=add(mul(P,E),mul(E,P));chk(rank(add(add(G,F),B))===0,"defect translation");const k=rank(sub(A,part(lab,m,0),part(lab,m,1)));chk(rank(B)===2*k,"cut defect rank");fr.push(rank(G));codeK=Math.max(codeK,k);stats.cutDefectChecks++}
    const total=fr.reduce((a,b)=>a+b,0),N=code.length;chk(N*codeK<=total,"mean cut bound");
    const {k,C}=complete(A,sizes);let extra=0;for(let i=r;i<b;i++){
      const rows=ix(n).filter(j=>lab[j]===i),cols=ix(n).filter(j=>lab[j]!==i),rho=rank(sub(A,rows,cols));extra+=rho;
      const bound=2+Math.ceil(Math.log2(Math.max(1,d)));chk(rho<=bound*codeK,"near-full row bound");
      // exact minimum separating cover by dynamic programming on block masks
      const goal=((1<<b)-1)^(1<<i),dp=Array(1<<b).fill(1e6);dp[0]=0;
      const sep=code.map(m=>((m>>i)&1)?((~m)&((1<<b)-1)):m);
      for(let t=0;t<(1<<b);t++)if(dp[t]<1e6)for(const s of sep)dp[t|s]=Math.min(dp[t|s],dp[t]+1);
      chk(dp[goal]<=bound&&rho<=dp[goal]*codeK,"separator covering proof");stats.separatorChecks++;
    }
    chk(k<=codeK+extra,"arbitrary cut approximation");stats.nearFullCodes++;
    // On small symplectic examples verify diagonal residual common Lagrangians
    // and the final residual symmetric isotropic restriction.
    if(n<=16){
      const W=[];for(let i=0;i<b;i++){const I=ix(n).filter(j=>lab[j]===i),T=iso([sub(M,I,I),sub(add(A,C),I,I)],I.length,I.length/2);chk(T!==null,"symmetric selfadjoint Lagrangian");stats.commonLagrangians++;for(const a of T){const v=Array(n).fill(0);I.forEach((j,l)=>v[j]=a[l]);W.push(v)}}
      const Q=mul(mul(W,C),tr(W));chk(rank(Q)<=rank(C),"restriction rank");const want=W.length-Math.ceil(rank(Q)/2);chk(iso([Q],W.length,want)!==null,"symmetric residual isotropic dimension");stats.residualIsotropy++;
    }
  }
  // Odd number of active symplectic blocks: F_x=(1 x^t+x 1^t) tensor I_2.
  for(const b of [3,5,7])for(let x=0;x<(1<<b);x++){
    const D=ix(b).map(i=>ix(b).map(j=>((x>>i)&1)^((x>>j)&1)));
    chk(rank(D)===(x===0||x===(1<<b)-1?0:2),"star defect rank");
    for(let y=0;y<(1<<b);y++){const z=x^y;const comm=D.map((row,i)=>row.map((v,j)=>v&(((z>>i)&1)^((z>>j)&1))));const want=x===0||x===(1<<b)-1||z===0||z===(1<<b)-1;chk((rank(comm)===0)===want,"star centrality");stats.starCentralityChecks++}
  }
  return stats;
}
console.log(JSON.stringify(audit()));
