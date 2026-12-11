function oddAudit(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const results={primeFields:0,regularBases:0,liftVertices:0,degreeChecks:0,wedgeChecks:0,baseTriangles:0,liftTriangles:0,expectedLiftTriangles:0,largeBandChecks:0};
  for(const Q of [5,7,11,13,17,19,23,29,31,37,41,43]){
    results.primeFields++;
    const inv=Array(Q).fill(0),square=Array(Q).fill(false);
    for(let x=1;x<Q;x++){square[x*x%Q]=true;for(let y=1;y<Q;y++)if(x*y%Q===1){inv[x]=y;break}assert(inv[x],"inverse")}
    for(let l=2;l<=Q;l++){
      const labels=Array.from({length:l},(_,i)=>i);
      // Match opposite labels, then place their pairs in the forbidden offset.
      const set=new Set(labels),pairs=[],single=[];
      for(const x of labels){const y=(Q-x)%Q;if(y!==x&&set.has(y)){if(x<y)pairs.push([x,y])}else single.push(x)}
      const slots=Array(l).fill(-1),s=Math.floor(l/2);
      if(l%2===0){for(let i=0;i<pairs.length;i++){slots[i]=pairs[i][0];slots[i+s]=pairs[i][1]}}
      else{for(let i=0;i<pairs.length;i++){slots[(2*i*s)%l]=pairs[i][0];slots[((2*i+1)*s)%l]=pairs[i][1]}}
      let pos=0;for(let i=0;i<l;i++)if(slots[i]<0)slots[i]=single[pos++];
      assert(new Set(slots).size===l,"placement");
      const maxk=2*Math.max(0,s-1);
      for(const k of new Set([0,Math.min(2,maxk),maxk])){
        const q=Q-1,n=l*q,adj=Array.from({length:n},()=>[]),E=Array.from({length:l},()=>new Uint8Array(l));
        for(let i=0;i<l;i++)for(let j=i+1;j<l;j++)if(Math.min(j-i,l-j+i)<=k/2){
          const a=(slots[i]+slots[j])%Q;assert(a!==0,"forbidden edge");E[i][j]=E[j][i]=1;
          for(let u=1;u<Q;u++){const v=a*inv[u]%Q;const x=i*q+u-1,y=j*q+v-1;adj[x].push(y);adj[y].push(x)}
        }
        results.regularBases++;results.liftVertices+=n;
        let bt=0,expected=0;
        for(let i=0;i<l;i++)for(let j=i+1;j<l;j++)if(E[i][j])for(let h=j+1;h<l;h++)if(E[i][h]&&E[j][h]){
          bt++;const a=(slots[i]+slots[j])%Q,b=(slots[i]+slots[h])%Q,c=(slots[j]+slots[h])%Q;
          expected+=square[a*b%Q*inv[c]%Q]?2:0;
        }
        let actual=0;const seen=new Uint8Array(n*n);
        for(let v=0;v<n;v++){
          const N=adj[v];assert(N.length===k,"degree");results.degreeChecks++;
          for(let i=0;i<N.length;i++)for(let j=i+1;j<N.length;j++){
            const a=Math.min(N[i],N[j]),b=Math.max(N[i],N[j]);assert(!seen[a*n+b],"C4");seen[a*n+b]=1;results.wedgeChecks++;
            if(v<a&&adj[a].includes(b))actual++;
          }
        }
        assert(actual===expected,"triangle multiplicity");results.baseTriangles+=bt;results.liftTriangles+=actual;results.expectedLiftTriangles+=expected;
      }
    }
  }
  for(let c=0n;c<=1000n;c++){
    const d=c===0n?2n:c===1n?4n:c===2n?4n:c===3n?6n:(c+5n)/2n*2n;
    const es=c===0n?[2n,3n]:c===1n?[2n,3n]:c===2n?[3n,4n,5n]:c===3n?[3n,4n,5n]:[3n,4n,5n,6n].map(i=>2n*c+i-d);
    const k=100n*(c+10n)**2n;
    for(const e of es){assert(e>=2n&&e<=d+1n,"base order");assert(e%2n===0n||e>=3n,"odd base");const N=(k+d)*(k+e);assert(N>=(k+c+1n)**2n&&N<(k+c+3n)**2n,"band");results.largeBandChecks++}
  }
  return results;
}
console.log(JSON.stringify(oddAudit(),null,2));
