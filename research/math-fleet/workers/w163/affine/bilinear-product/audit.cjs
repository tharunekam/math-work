"use strict";
function audit(){
  const ok=(b)=>{if(!b)throw Error("audit failed")};
  let seed=1632026;
  const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  const parity=n=>{let b=0;while(n){n&=n-1;b^=1}return b};
  const span=vs=>{let S=[0];for(const v of vs)if(!S.includes(v))S=S.concat(S.map(x=>x^v));return S.sort((a,b)=>a-b)};
  const basis=V=>{let B=[],S=[0];for(const v of V)if(!S.includes(v)){B.push(v);S=span(B)}return B};
  const spaces=(n,d)=>{let S=[[0]];for(let j=0;j<d;j++){let M=new Map();for(const V of S)for(let v=1;v<(1<<n);v++)if(!V.includes(v)){let W=V.concat(V.map(x=>x^v)).sort((a,b)=>a-b);M.set(W.join(","),W)}S=[...M.values()]}return S};
  const all=new Map(),get=(n,d)=>{let key=n+":"+d;if(!all.has(key))all.set(key,spaces(n,d));return all.get(key)};
  let counts={trials:0,kernelChecks:0,basisEquations:0,profileIncidence:0,goodInternalSpaces:0,deletionChecks:0,positiveEditTrials:0,productWitnesses:0,tetrahedra:0,trianglePotential:0,polynomialFeatureChecks:0};
  for(let t=0;t<180;t++){
    const a=3+rng(2),m=4+rng(2),s=1+rng(2),d=1+rng(2),r=rng(2),n0=m-r*s;
    if(n0<d)continue;
    const N=1<<a,M=1<<m,P=(1<<s)-1,Q=(1<<d)-1;
    const Aall=get(a,s),Uall=get(m,d);
    const matrices=Array.from({length:r},()=>Array.from({length:a},()=>rng(M)));
    const coeff=(B,v)=>B.reduce((w,row,i)=>w^((v>>i&1)?row:0),0);
    const bits=(v,z)=>matrices.reduce((x,B,i)=>x|(parity(coeff(B,v)&z)<<i),0);
    const table=Array.from({length:N},()=>Array.from({length:1<<r},()=>rng(2)));
    const c=table.map(x=>x[0]);
    const maxE=Math.floor((N-1)*((1<<n0)-1)/(4*P*Q)),e=rng(maxE+1);
    if(e>0)counts.positiveEditTrials++;
    const edits=new Set();while(edits.size<e)edits.add((1+rng(N-1))*M+1+rng(M-1));
    const profile=Array(N).fill(0);for(const x of edits)profile[Math.floor(x/M)]++;
    const bound=((1<<n0)-1)/(2*Q);
    let good=0,sum=0;
    for(const A of Aall){
      const av=A.slice(1),ba=basis(A);
      const W=Array.from({length:M},(_,i)=>i).filter(z=>ba.every(v=>bits(v,z)===0));
      ok(W.length>=(1<<n0));
      for(let z=0;z<M;z++){ok(W.includes(z)===av.every(v=>bits(v,z)===0));counts.kernelChecks++;counts.basisEquations+=ba.length*r}
      const rowSum=av.reduce((x,v)=>x+profile[v],0);sum+=rowSum;
      if(rowSum>bound)continue;
      good++;counts.goodInternalSpaces++;
      const E=W.filter(z=>z!==0&&av.some(v=>edits.has(v*M+z)));
      ok(E.length<=rowSum);
      const contained=Uall.filter(U=>U.every(z=>W.includes(z)));
      const clean=contained.filter(U=>U.every(z=>!E.includes(z)));
      ok(clean.length*2>=contained.length);counts.deletionChecks+=contained.length;
      if(counts.productWitnesses<110&&clean.length>0){
        const U=clean[rng(clean.length)],X=A.flatMap(v=>U.map(z=>[v,z]));
        const k=(x,y)=>x[1]===y[1]?c[x[0]^y[0]]:0;
        const tri=(x,y,z)=>{
          if(x[1]===y[1]&&y[1]===z[1])return c[x[0]^y[0]]^c[x[0]^z[0]]^c[y[0]^z[0]];
          let p,q,w;
          if(x[1]===y[1]){p=x;q=y;w=z}else if(x[1]===z[1]){p=x;q=z;w=y}else if(y[1]===z[1]){p=y;q=z;w=x}else return 0;
          const v=p[0]^q[0],u=p[1]^w[1];return table[v][bits(v,u)]^Number(edits.has(v*M+u));
        };
        for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++)for(let l=j+1;l<X.length;l++){ok(tri(X[i],X[j],X[l])===(k(X[i],X[j])^k(X[i],X[l])^k(X[j],X[l])));counts.trianglePotential++}
        for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++)for(let l=j+1;l<X.length;l++)for(let p=l+1;p<X.length;p++){
          ok((tri(X[i],X[j],X[l])^tri(X[i],X[j],X[p])^tri(X[i],X[l],X[p])^tri(X[j],X[l],X[p]))===0);counts.tetrahedra++
        }
        counts.productWitnesses++;
      }
    }
    ok(sum*(N-1)===Aall.length*P*e);ok(good*2>=Aall.length);counts.profileIncidence+=Aall.length;counts.trials++;
    // Random degree-two row-polynomial restrictions, expanded using finite differences
    // in the chosen internal basis. The feature is linear in z, coefficients are masks.
    const lin=Array.from({length:a},()=>rng(M)),quad=Array.from({length:a},(_,i)=>Array.from({length:a},(_,j)=>i<j?rng(M):0));
    const row=v=>{let x=0;for(let i=0;i<a;i++)if(v>>i&1){x^=lin[i];for(let j=i+1;j<a;j++)if(v>>j&1)x^=quad[i][j]}return x};
    for(const A of Aall){const B=basis(A),coef=B.map(row);for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++)coef.push(row(B[i]^B[j])^row(B[i])^row(B[j]));for(let z=0;z<M;z++){ok(coef.every(c=>!parity(c&z))===A.every(v=>!parity(row(v)&z)));counts.polynomialFeatureChecks++}}
  }
  return counts;
}
console.log(JSON.stringify(audit()));
