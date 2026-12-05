"use strict";

function edgeID(x, i, n) {
  return i * (1 << (n-1)) + ((x >> (i+1)) << i) + (x & ((1 << i)-1));
}

function inspect(n, mask, testMatrix) {
  const N = 1 << n;
  const edge = (v, i) => Number((mask >> BigInt(edgeID(v,i,n))) & 1n);
  const sign = (v, i) => 2*edge(v,i)-1;
  const degree = Array.from({length:N}, (_,x) =>
    Array.from({length:n}, (_,i) => edge(x,i)).reduce((a,b)=>a+b,0));
  const t = degree.map(d=>2*d-n);
  const rows = Array.from({length:n},(_,i)=>
    Array.from({length:N},(_,x)=>(x & (1<<i)) ? 0 : edge(x,i)).reduce((a,b)=>a+b,0));
  const hist = [0,0,0,0,0], empty = [];
  for (let x=0; x<N; x++) for (let i=0; i<n; i++) for (let j=0; j<i; j++) {
    if (x & ((1<<i)|(1<<j))) continue;
    const c=edge(x,i)+edge(x,j)+edge(x^(1<<i),j)+edge(x^(1<<j),i);
    hist[c]++;
    if (c===0) empty.push([x,i,j]);
  }
  if (hist[4]) return null;
  const faceCount=hist.reduce((a,b)=>a+b), noTwo=hist[2]===0;
  let movement=0, posThird=0, posFirst=0;
  for (let x=0; x<N; x++) {
    posThird+=Math.max(t[x],0)**3;
    posFirst+=Math.max(t[x],0);
    for (let i=0; i<n; i++) movement+=Math.abs(t[x]-t[x^(1<<i)]);
  }
  if (posThird > n*posFirst+(n-1)*movement+8*(n-2)*hist[2])
    throw Error("exact robust moment bound");
  const emptyCorrelation=empty.reduce((sum,[x,i,j]) =>
    sum+t[x]+t[x^(1<<i)]+t[x^(1<<j)]+t[x^(1<<i)^(1<<j)],0);
  const transportBound=-8*empty.length+4*(n-2)*hist[2];
  if(emptyCorrelation>transportBound)throw Error("empty-degree transport");
  const total=t.reduce((sum,x)=>sum+x,0), squareTotal=t.reduce((sum,x)=>sum+x*x,0);
  const covarianceNumerator=Math.max(0,(total+2*N)*empty.length-N*(n-2)*hist[2]);
  if(covarianceNumerator**2 > (N*squareTotal-total**2)*empty.length*(faceCount-empty.length))
    throw Error("empty-degree covariance");
  let flags=0, starChecks=0, highMinimum=false, localBudgetChecks=0;
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) for(let c=b+1;c<n;c++)
    for(let root=0;root<N;root++) {
      if(root & ((1<<a)|(1<<b)|(1<<c)))continue;
      let rungExcess=0,twoFaces=0;
      for(const [i,j,k] of [[a,b,c],[a,c,b],[b,c,a]]) for(let side=0;side<2;side++) {
        const x=root^(side<<k), corners=[x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)];
        const count=edge(x,i)+edge(x,j)+edge(x^(1<<i),j)+edge(x^(1<<j),i);
        if(count===2)twoFaces++;
        if(count===0)rungExcess+=Math.max(0,corners.reduce((s,v)=>s+edge(v,k),0)-2);
      }
      if(rungExcess>2*twoFaces)throw Error("three-cube excess budget");
      localBudgetChecks++;
    }
  if (noTwo) {
    const diag=Array.from({length:N},()=>new Uint8Array(N));
    let correlation=0;
    for (const [x,i,j] of empty) {
      const y=x^(1<<i), z=x^(1<<j), w=y^(1<<j);
      const sites=[x,y,z,w];
      for(let k=0;k<n;k++) if(k!==i&&k!==j) {
        if(sites.reduce((s,v)=>s+edge(v,k),0)>2) throw Error("rung bound");
        flags++;
      }
      const sum=sites.reduce((s,v)=>s+t[v],0);
      if(sum> -8) throw Error("corner degree bound");
      correlation+=sum;
      diag[x][w]=diag[w][x]=diag[y][z]=diag[z][y]=1;
    }
    highMinimum=degree.every(d=>2*d>=n);
    if(highMinimum && empty.length) throw Error("minimum degree excludes empty squares");
    for(let root=0;root<N;root++) {
      const flipped=(x,i)=>edge(x,i)^Number(x===root || (x^(1<<i))===root);
      let alteredDegree=0;
      for(let i=0;i<n;i++) alteredDegree+=flipped(root,i);
      if(alteredDegree!==n-degree[root]) throw Error("star complement size");
      let alteredEdges=0;
      for(let x=0;x<N;x++) for(let i=0;i<n;i++)
        if(!(x & (1<<i))) alteredEdges+=flipped(x,i);
      if(alteredEdges+2*degree[root]!==rows.reduce((a,b)=>a+b,0)+n)
        throw Error("exact star complement edge count");
      for(let x=0;x<N;x++) for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
        if(x & ((1<<i)|(1<<j))) continue;
        if(flipped(x,i)+flipped(x,j)+flipped(x^(1<<i),j)+flipped(x^(1<<j),i)===4)
          throw Error("complementary star feasibility");
      }
      starChecks++;
    }
    if (testMatrix) {
      let cubeSum=0, first=t.reduce((a,b)=>a+b,0);
      for(let x=0;x<N;x++) {
        const square=new Int16Array(N);
        for(let i=0;i<n;i++) for(let j=0;j<n;j++) {
          const y=x^(1<<i), z=y^(1<<j);
          square[z]+=sign(x,i)*sign(y,j);
        }
        for(let y=0;y<N;y++) {
          if(square[y]!==n*Number(x===y)+2*diag[x][y]) throw Error("signed square");
          cubeSum+=square[y]*t[x];
        }
      }
      if(cubeSum!==n*first+2*correlation || cubeSum>n*first-16*empty.length)
        throw Error("signed cube");
    }
  }
  return {hist,rows,noTwo,flags,starChecks,highMinimum,localBudgetChecks,emptyCorrelation,transportBound};
}

function verify() {
  const dimensions=[];
  for(const n of [2,3]) {
    let squareFree=0,noTwo=0,rungFlags=0,starChecks=0,highMinimum=0,localBudgetChecks=0;
    for(let k=0;k<2**(n*2**(n-1));k++) {
      const h=inspect(n,BigInt(k),true);
      if(!h) continue;
      squareFree++; if(h.noTwo) noTwo++;
      rungFlags+=h.flags; starChecks+=h.starChecks; highMinimum+=Number(h.highMinimum); localBudgetChecks+=h.localBudgetChecks;
    }
    dimensions.push({n,squareFree,noTwo,rungFlags,starChecks,highMinimum,localBudgetChecks});
  }
  const n=6, baseCorners=[0,1,3,2], baseAxes=[0,1,0,1];
  const hex="c303500080a0c0000023a001200130001002000500204", mask=BigInt("0x"+hex);
  const witness=inspect(n,mask,true);
  if(!witness || !witness.noTwo) throw Error("witness face check");
  const has=(v,i)=>Number((mask>>BigInt(edgeID(v,i,n)))&1n);
  for(let s=0;s<4;s++) {
    const v=baseCorners[s],i=baseAxes[s],k=s+2;
    if(has(v,i) || !has(v,k) || !has(v^(1<<k),i) || !has(v^(1<<i),k))
      throw Error("designated detour");
  }
  return {dimensions,sixCube:{mask:hex,...witness,base:[0,1,3,2],detourAxes:[2,3,4,5]}};
}

if (typeof module !== "undefined") module.exports={verify};
if (typeof require !== "undefined" && require.main===module)
  console.log(JSON.stringify(verify(),null,2));
