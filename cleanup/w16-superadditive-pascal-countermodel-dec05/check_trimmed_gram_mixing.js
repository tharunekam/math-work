function replay(){
  let graphs=0, subsets=0, gramPairs=0, subsetChecks=0, crossChecks=0;
  const check=(p,msg)=>{if(!p)throw Error(msg)};
  function test(n,mask){
    graphs++;
    let A=Array.from({length:n},()=>Array(n).fill(0)),k=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,k++)A[i][j]=A[j][i]=((mask>>k)&1)?1:-1;
    const q=A.map(r=>r.reduce((a,b)=>a+b,0)),Q=q.reduce((a,b)=>a+b*b,0);
    let T=0;
    const cc=Array.from({length:n},()=>Array(n).fill(0));
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      let c=0;for(let v=0;v<n;v++)if(A[i][v]===A[i][j]&&A[j][v]===A[i][j])c++;
      cc[i][j]=cc[j][i]=c;T=Math.max(T,c);
    }
    const s=4*T+5-n;check(s>=0&&3*Q<=n*(n-1)*s,"Goodman");
    const B=A.map((r,i)=>r.map((a,j)=>i===j?q[i]:a));
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      const gram=B[i].reduce((a,b,v)=>a+b*B[j][v],0);
      check(gram===(i===j?n-1+q[i]*q[i]:s-1-4*(T-cc[i][j])),"shifted Gram");
      gramPairs++;
    }
    for(let u=1;u<(1<<n);u++){
      let S=[];for(let i=0;i<n;i++)if(u>>i&1)S.push(i);
      const m=S.length,D=Math.max(...S.map(i=>Math.abs(q[i])));
      const v=B.map(r=>S.reduce((a,j)=>a+r[j],0));
      const L=v.reduce((a,b)=>a+b*b,0),qS=S.reduce((a,i)=>a+q[i]*q[i],0);
      const H=m*(n-m+s*(m-1))+qS;
      const z=S.reduce((a,i)=>a+v[i]-q[i],0),uQ=S.reduce((a,i)=>a+q[i],0);
      check(L<=H,"shifted norm");check((z+uQ)**2<=m*L,"shifted CS");
      const excess=Math.max(0,Math.abs(z)-m*D);
      check(excess**2<=m*m*(n-m+s*(m-1)+D*D),"trimmed discrepancy");
      subsets++;subsetChecks+=3;
      if(n<=5)for(let w=1;w<(1<<n);w++)if(!(w&u)){
        let count=0,e=0;for(let i=0;i<n;i++)if(w>>i&1){count++;e+=v[i]}
        check(e*e<=count*H,"disjoint mixing");crossChecks++;
      }
    }
  }
  for(let n=3;n<=6;n++)for(let m=0;m<(1<<(n*(n-1)/2));m++)test(n,m);
  return {graphs,subsets,gramPairs,subsetChecks,crossChecks,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
