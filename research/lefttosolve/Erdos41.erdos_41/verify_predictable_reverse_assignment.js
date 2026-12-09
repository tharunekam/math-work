// Exact finite regression for PredictableReverseAssignment.md; no asymptotic/kernel claim.
console.log(JSON.stringify((function main() {
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
  const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);assert(b>0n,"denom");let g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
  const eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
  const one=F(1),zero=F(0),P=8,m=4,N=5;
  const subsets=Array.from({length:1<<N},(_,mask)=>Array.from({length:N},(_,x)=>x).filter(x=>mask>>x&1));
  function b3(a){let z=new Set;for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let t=a[i]+a[j]+a[k];if(z.has(t))return false;z.add(t)}return true}
  const good=subsets.filter(b3);
  const result={trajectories:0,expectationChecks:0,assignmentIdentities:0,auxiliaryIntegrals:0,budgetChecks:0,zeroProbabilitySlots:0,repeatedHits:0,positiveMultiTargetConflicts:0,positiveRareTails:0,nonvacuousRareTails:0,rareTailChecks:0,widthWords:0,widthBounds:0,residueCases:0,polynomialChecks:0};
  function recurse(model,mode,i,hist,probRows,weightRows,used,intensity,pp,paths){
    if(i===m){paths.push({hist,probRows,weightRows,pp});return}
    const counts=Array(N).fill(0),h=hist.reduce((a,x)=>a*7+x+1,model+2);
    for(let j=0;j<P;j++){let x=(j*j+(model+1)*j+h*(j+2)+i*3+Math.floor(j/3)*(h+1))%N;counts[x]++}
    const weights=counts.map((p,x)=>{
      if(mode===0)return Math.min(P-used[x],(h*(x+1)+x*3+model+i*2)%9);
      let cap=mode===1?4:2;return (Math.min(intensity[x]+p,cap)-Math.min(intensity[x],cap))*P/cap;
    });
    for(let x=0;x<N;x++){assert(weights[x]>=0&&used[x]+weights[x]<=P,"budget");result.budgetChecks++;if(counts[x]===0)result.zeroProbabilitySlots++}
    const nextUsed=used.map((v,x)=>v+weights[x]),nextIntensity=intensity.map((v,x)=>v+counts[x]);
    for(let x=0;x<N;x++)if(counts[x])recurse(model,mode,i+1,hist.concat(x),probRows.concat([counts]),weightRows.concat([weights]),nextUsed,nextIntensity,mul(pp,F(counts[x],P)),paths);
  }
  function assignSum(path,S){
    const {hist,probRows,weightRows}=path;
    function go(j,used){if(j===S.length)return one;let x=S[j],a=zero;for(let i=0;i<m;i++)if(hist[i]===x&&!(used>>i&1)&&weightRows[i][x])a=add(a,mul(F(weightRows[i][x],probRows[i][x]),go(j+1,used|1<<i)));return a}
    return go(0,0);
  }
  function integrateAux(path,S){
    let a=zero;
    function go(j,assign){
      if(j<S.length){for(let u=0;u<P;u++){
        let k=-1,c=0;for(let i=0;i<m;i++){c+=path.weightRows[i][S[j]];if(u<c){k=i;break}}
        go(j+1,assign.concat(k));
      }return}
      if(assign.some(i=>i<0))return;
      if(new Set(assign).size!==assign.length){result.positiveMultiTargetConflicts++;return}
      let v=one;for(let j=0;j<S.length;j++){let i=assign[j],x=S[j];if(path.hist[i]!==x)return;v=mul(v,F(P,path.probRows[i][x]))}a=add(a,v)
    }
    go(0,[]);return mul(a,F(1,BigInt(P)**BigInt(S.length)));
  }
  for(let model=0;model<8;model++)for(let mode=0;mode<3;mode++){
    let paths=[];recurse(model,mode,0,[],[],[],Array(N).fill(0),Array(N).fill(0),one,paths);
    let total=zero,expect=subsets.map(()=>zero),rareTail=Array(N+1).fill(zero);
    for(let k=0;k<paths.length;k++){
      let path=paths[k];total=add(total,path.pp);result.trajectories++;
      if(new Set(path.hist).size<m)result.repeatedHits++;
      let H=Array(N).fill(zero);
      for(let i=0;i<m;i++){let x=path.hist[i];H[x]=add(H[x],F(path.weightRows[i][x],path.probRows[i][x]))}
      for(let si=0;si<subsets.length;si++){
        let S=subsets[si],v=S.reduce((a,x)=>mul(a,H[x]),one);
        assert(eq(v,assignSum(path,S)),"matching identity");result.assignmentIdentities++;
        expect[si]=add(expect[si],mul(path.pp,v));
        if(k<3&&S.length<=3){assert(eq(v,integrateAux(path,S)),"threshold integration");result.auxiliaryIntegrals++}
      }
      if(mode){
        let cap=mode===1?4:2,rare=new Set,acc=Array(N).fill(0);
        for(let i=0;i<m;i++){let x=path.hist[i];for(let y=0;y<N;y++)acc[y]+=path.probRows[i][y];if(acc[x]<=cap){rare.add(x);assert(path.weightRows[i][x]*cap===P*path.probRows[i][x],"rare ratio")}}
        let alpha=Math.max(...good.filter(S=>S.every(x=>rare.has(x))).map(S=>S.length));
        for(let t=1;t<=alpha;t++)rareTail[t]=add(rareTail[t],path.pp)
      }
    }
    assert(eq(total,one),"trajectory probability");
    for(let e of expect){assert(le(e,one),"reverse expectation");result.expectationChecks++}
    if(mode){let cap=mode===1?4:2;for(let t=1;t<=N;t++){
      let bound=mul(F(good.filter(S=>S.length===t).length),F(BigInt(cap)**BigInt(t),BigInt(P)**BigInt(t)));
      assert(le(rareTail[t],bound),"rare tail");result.rareTailChecks++;
      if(rareTail[t][0]>0n)result.positiveRareTails++;
      if(rareTail[t][0]>0n&&!le(one,bound))result.nonvacuousRareTails++;
    }}
  }
  function permute(a,rest,visit){if(!rest.length){visit(a);return}for(let i=0;i<rest.length;i++)permute(a.concat(rest[i]),rest.slice(0,i).concat(rest.slice(i+1)),visit)}
  for(let n=1;n<=8;n++){
    let widths=Array(n+1).fill(0n);
    permute([],Array.from({length:n},(_,i)=>i),a=>{
      let col=a.map(()=>1),out=Array(n);
      for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(a[j]>a[i])col[i]=Math.max(col[i],col[j]+1);
      let r=Math.max(...col);widths[r]++;for(let i=0;i<n;i++)out[a[i]]=col[i];
      let reconstructed=col.map(c=>{let v=out.indexOf(c);assert(v>=0,"decode missing");out[v]=0;return v});
      assert(a.every((x,i)=>x===reconstructed[i]),"width decode");result.widthWords++;
    });
    let c=0n;for(let r=1;r<=n;r++){c+=widths[r];assert(c<=BigInt(r)**BigInt(2*n),"width count");result.widthBounds++}
  }
  for(let k=1;k<=3;k++)for(let l=1;l<=3;l++)for(let a=0;a+k<=3;a++)for(let b=0;b+l<=3;b++){
    if((a+3*k)%7===(b+3*l)%7)assert(a===b&&k===l,"mod-seven repair");result.residueCases++;
  }
  const Z=(a,b,c)=>a**3n+b**3n+c**3n+6n*a*b*c;
  const U=(a,b,c)=>3n*(a*a*(b+c)+b*b*(a+c)+c*c*(a+b));
  for(let z=0n;z<=20n;z++)for(let v=0n;v<=20n;v++)for(let u=0n;u<=20n;u++){
    let a=z+v+u,b=z+v,c=z,s=a+b+c;
    assert(4n*Z(a,b,c)===s**3n+3n*(2n*v+u)*u*u+3n*z*(2n*v+u)**2n+9n*z*z*(2n*v+u)+9n*z**3n,"ordered polynomial");
    assert(Z(a,b,c)+U(a,b,c)===s**3n,"partition");assert(4n*U(a,b,c)<=3n*s**3n,"unit upper");result.polynomialChecks+=3;
  }
  for(let n=0n;n<=100n;n++){assert(4n*U(n,n,0n)===3n*(2n*n)**3n,"attainment");result.polynomialChecks++}
  return result;
})(),null,2));
