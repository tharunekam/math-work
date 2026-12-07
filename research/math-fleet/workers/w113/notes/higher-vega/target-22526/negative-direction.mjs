// An integer matrix Q and an exact nonnegative witness of negative quadratic energy.
export function negativeDirection(Q) {
  const n=Q.length;
  if(n>14||n===0||Q.some((row,i)=>row.length!==n||row.some((x,j)=>typeof x!=='bigint'||x!==Q[j][i])))throw Error('expected a symmetric integer matrix of size 1 to 14');
  function check(v) {
    const e=v.reduce((s,x,i)=>s+x*v.reduce((t,y,j)=>t+y*Q[i][j],0n),0n);
    if(e>=0n||v.some(x=>x<0n))throw Error('invalid negative witness');
    return v;
  }
  for(let i=0;i<n;i++){
    if(Q[i][i]<0n)return check(Q.map((_,j)=>i===j?1n:0n));
    if(Q[i][i]===0n)for(let j=0;j<n;j++)if(Q[i][j]<0n){
      const v=Array(n).fill(0n);v[j]=1n;v[i]=Q[j][j]>0n?1n+Q[j][j]/(-2n*Q[i][j]):1n;
      return check(v);
    }
  }
  const active=Q.map((r,i)=>r.some(x=>x<0n)?i:-1).filter(i=>i>=0);
  for(let mask=1;mask<(1<<active.length);mask++){
    const I=active.filter((_,j)=>(mask>>j)&1),m=I.length;
    if(I.some(i=>I.every(j=>Q[i][j]>=0n)))continue;
    const A=I.map(i=>I.map(j=>Q[i][j]).concat(-1n));
    let d=1n,singular=false;
    for(let k=0;k<m-1;k++){
      let p=k;while(p<m&&A[p][k]===0n)p++;
      if(p===m){singular=true;break;}
      if(p!==k)[A[k],A[p]]=[A[p],A[k]];
      const z=A[k][k];
      for(let i=k+1;i<m;i++){
        for(let j=k+1;j<=m;j++)A[i][j]=(A[i][j]*z-A[i][k]*A[k][j])/d;
        A[i][k]=0n;
      }
      d=z;
    }
    d=A[m-1][m-1];if(singular||!d)continue;
    const v=Array(m).fill(0n);
    for(let i=m-1;i>=0;i--){
      let z=d*A[i][m];for(let j=i+1;j<m;j++)z-=A[i][j]*v[j];
      if(z%A[i][i])throw Error('inexact back substitution');
      v[i]=z/A[i][i];
    }
    if(v.every(x=>x*d>0n)){
      const w=Array(n).fill(0n);I.forEach((j,k)=>w[j]=d>0n?v[k]:-v[k]);
      return check(w);
    }
  }
  return null;
}

// Mixed entries between distinct components are nonnegative, so their contributions can be dropped.
export function negativeDirectionByComponents(Q) {
  const n=Q.length;
  if(!n||Q.some((row,i)=>row.length!==n||row.some((x,j)=>typeof x!=='bigint'||x!==Q[j][i])))throw Error('expected a nonempty symmetric integer matrix');
  const seen=new Set();
  for(let start=0;start<n;start++){
    if(seen.has(start))continue;
    const vertices=[start];seen.add(start);
    for(let k=0;k<vertices.length;k++)for(let j=0;j<n;j++){
      if(!seen.has(j)&&Q[vertices[k]][j]<0n){vertices.push(j);seen.add(j);}
    }
    if(vertices.length===1 && Q[start][start]>=0n)continue;
    if(vertices.length>14)throw Error('negative component exceeds exact enumeration limit');
    const w=negativeDirection(vertices.map(i=>vertices.map(j=>Q[i][j])));
    if(w){const out=Array(n).fill(0n);vertices.forEach((v,k)=>{out[v]=w[k];});return out;}
  }
  return null;
}
