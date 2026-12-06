'use strict';
function replay(){
  const stats={graphs:{},squareFree:{},supports:0,zeroSupportChecks:0,projectionChecks:0,projectionEqualities:0,covarianceChecks:0,budgetChecks:0,tailChecks:0,rootVarianceChecks:0,signedMomentChecks:0,syntheticMatrices:0};
  const check=(cond,label)=>{if(!cond)throw Error(label)};
  const sum=a=>a.reduce((a,b)=>a+b,0),sq=a=>a*a;
  const pc=a=>{let c=0;while(a){a&=a-1;c++}return c};
  const fw=a=>{let b=a.slice();for(let d=1;d<b.length;d*=2)for(let i=0;i<b.length;i+=2*d)for(let j=0;j<d;j++){let u=b[i+j],v=b[i+j+d];b[i+j]=u+v;b[i+j+d]=u-v}return b};
  let seed=0x24e58d06;
  const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  function projection(A,J){
    const m=J.length,n=A.length,r=A.map(sum),R=sum(r),energy=sum(A.flat().map(sq)),r2=sum(r.map(sq));
    if(m<2){check(energy===0&&r2===0,"m<2");return}
    check(r2<=(m-1)*energy,"tail");stats.tailChecks++;
    check(m*m*energy>=2*m*r2-R*R,"relaxed projection");
    if(m===2){check(2*energy===R*R,"m=2 exact");return}
    let D=(m-1)*(m-2),B=A.map((row,i)=>row.map((_,j)=>i!==j&&J.includes(i)&&J.includes(j)?(m-1)*(r[i]+r[j])-R:0));
    check(B.every((row,i)=>sum(row)===D*r[i]),"projection row sums");
    let res=A.flatMap((row,i)=>row.map((a,j)=>D*a-B[i][j]));
    check(sum(res.map(sq))===D*D*energy-sum(B.flat().map(sq)),"Pythagorean");
    check(D*energy>=2*(m-1)*r2-R*R,"sharp projection");
    if(D*energy===2*(m-1)*r2-R*R)stats.projectionEqualities++;
    stats.projectionChecks++;
  }
  function graph(n,mask){
    let N=1<<n,edges=[],f=Array.from({length:n},()=>Array(N).fill(0));
    for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x>>i&1))edges.push([i,x]);
    edges.forEach(([i,x],b)=>{if(mask>>BigInt(b)&1n)f[i][x]=f[i][x^(1<<i)]=1});
    let E=Array.from({length:n},()=>Array.from({length:n},()=>Array(N).fill(0))),full=false;
    let counts=[0,0,0,0,0],opposite=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++){
      let a=f[i][x],b=f[j][x],c=f[i][x^(1<<j)],d=f[j][x^(1<<i)],k=a+b+c+d;
      E[i][j][x]=E[j][i][x]=+(k===0);
      if(!(x>>i&1)&&!(x>>j&1)){counts[k]++;if(k===4)full=true;if(k===2&&(a+c===2||b+d===2))opposite++}
    }
    stats.graphs[n]=(stats.graphs[n]||0)+1;
    if(!full)stats.squareFree[n]=(stats.squareFree[n]||0)+1;
    const F=f.map(fw),A=E.map(row=>row.map(fw));
    let B=0,Y=0,Z=0,U=0,M=0,T=0,C=0,physB=0,edgeTotal=sum(f.flat()),d2=0;
    for(let i=0;i<n;i++){M+=F[i][0]*sum(A[i].map(a=>a[0]));for(let j=0;j<n;j++)for(let x=0;x<N;x++)physB+=f[i][x]*f[i][x^(1<<j)]}
    for(let x=0;x<N;x++)d2+=sq(sum(f.map(row=>row[x])));
    for(let S=0;S<N;S++){
      const J=Array.from({length:n},(_,i)=>i).filter(i=>!(S>>i&1)),m=J.length;
      const a=A.map(row=>row.map(x=>x[S])),g=F.map(x=>x[S]),r=a.map(sum),R=sum(r),en=sum(a.flat().map(sq));
      check(a.every((row,i)=>row.every((z,j)=>z===a[j][i]&&((i!==j&&J.includes(i)&&J.includes(j))||z===0))),"vacancy support");
      check(g.every((v,i)=>J.includes(i)||v===0),"row support");
      stats.supports++;stats.zeroSupportChecks++;
      projection(a,J);
      let norm=0;
      for(let i of J)for(let j of J)if(i!==j)norm+=sq(g[i]+g[j]);
      check(norm===2*(m-2)*sum(g.map(sq))+2*sq(sum(g)),"symmetric dual norm");
      if(S===0)continue;
      B+=en;Y+=sum(r.map(sq));Z+=R*R;U+=sum(g.map(sq));T+=norm;C+=sum(g.map((z,i)=>z*r[i]));
    }
    check(C===-M,"vacancy covariance");check(4*M*M<=B*T,"dual Cauchy");stats.covarianceChecks++;
    let sumE=sum(E.flat(2)),sumA0=sum(A.flat().map(a=>sq(a[0])));
    check(B===N*sumE-sumA0,"Parseval pair budget");stats.budgetChecks++;
    check(M*M<=U*Y,"row covariance Cauchy");
    // common scale n^4 N^2 for pair, marked and root energies
    let bb=n*n*B,yy=n*Y,zz=Z;
    for(const [a,b] of [[1,4],[1,2],[3,4],[1,1]]){
      check(2*yy*a*a*b<=(b+2*a)*a*a*bb+b*b*b*zz,"root variance bound");stats.rootVarianceChecks++;
    }
    // Verify the exact physical-space identity for the dual factor:
    // T = (n-2)*2 sum_{i,S!=0} F^2 - 2 sum |S| F^2 + 2 sum_S (sum_i F)^2
    let L=0,DD=0;
    for(let S=1;S<N;S++){L+=pc(S)*sum(F.map(a=>sq(a[S])));DD+=sq(sum(F.map(a=>a[S])))}
    check(T===2*(n-2)*U-2*L+2*DD,"dual aggregate norm");
    check(2*L===n*N*edgeTotal-N*physB,"opposite-pair Dirichlet identity");
    if(!full&&n>=2){
      let ss=counts[0]-opposite;
      check(4*d2-4*n*edgeTotal+n*n*N===n*N+8*ss,"signed degree identity");
      stats.signedMomentChecks++;
    }
    return {edges:edgeTotal/2,squareFree:!full};
  }
  for(let n=1;n<=3;n++){let e=n*(1<<(n-1));for(let mask=0;mask<2**e;mask++)graph(n,BigInt(mask))}
  check(stats.squareFree[3]===2902,"Q3 catalogue");
  for(let n of [4,5,6])for(let a=0;a<128;a++){
    const e=n*(1<<(n-1));let mask=0n;
    for(let b=0;b<e;b++)if((rng()&255)<(a%4===0?96:a%4===1?128:a%4===2?160:192))mask|=1n<<BigInt(b);
    graph(n,mask);
  }
  let known=graph(5,0xb6df79ef7a97e95cbff4n);
  check(known.edges===55&&known.squareFree,"known 55-edge Q5");
  for(let n=3;n<=10;n++)for(let k=0;k<96;k++){
    const J=Array.from({length:n},(_,i)=>i).filter(()=>rng()%3!==0),A=Array.from({length:n},()=>Array(n).fill(0));
    for(let i of J)for(let j of J)if(i<j)A[i][j]=A[j][i]=(rng()%15)-7;
    projection(A,J);stats.syntheticMatrices++;
  }
  return {algorithm:"literal edge flags and exact integer Walsh transforms; no numerical tolerance",...stats,knownQ5:known};
}
console.log(JSON.stringify(replay(),null,2));
