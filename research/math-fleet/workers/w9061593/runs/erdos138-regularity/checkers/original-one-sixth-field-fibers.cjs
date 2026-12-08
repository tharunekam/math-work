"use strict";

function checkActualFreimanRows() {
  const primes=[2,3,5,7,11,13,17];
  const out={quadDomains:0,aboveThreshold:0,sixFreimanSpaces:0,affineSpaceDimensionTwo:0,largerSpacesBelowThreshold:0,byPrime:[]};
  const fail=(msg)=>{throw new Error(msg);};
  const mod=(x,p)=>(x%p+p)%p;
  function nullity(p,A) {
    const m=A.length,target=Math.max(0,m-2),basis=new Array(m).fill(null),inverse=[];
    for(let x=1;x<p;x++)for(let y=1;y<p;y++)if(x*y%p===1){inverse[x]=y;break;}
    let rank=0;
    function add(row) {
      for(let j=0;j<m;j++) {
        const e=row[j];
        if(!e)continue;
        if(basis[j]){const old=basis[j];for(let k=j;k<m;k++)row[k]=mod(row[k]-old[k]*e,p);}
        else {const scale=inverse[e];for(let k=j;k<m;k++)row[k]=row[k]*scale%p;basis[j]=row;rank++;break;}
      }
    }
    let current=new Map([[0,new Uint8Array(m)]]);
    for(let level=1;level<=6&&rank<target;level++) {
      const next=new Map();
      for(const [z,v] of current)for(let j=0;j<m;j++) {
        const y=(z+A[j])%p,t=v.slice();t[j]=(t[j]+1)%p;
        if(next.has(y)){const other=next.get(y),d=t.slice();for(let k=0;k<m;k++)d[k]=mod(t[k]-other[k],p);add(d);}
        else next.set(y,t);
        if(rank===target)return m-rank;
      }
      current=next;
    }
    return m-rank;
  }
  for(const p of primes) {
    let spaces=0,eligible=0,quad=0;
    for(let mask=1;mask<(1<<p);mask++) {
      const A=[];
      for(let j=0;j<p;j++)if(mask&(1<<j))A.push(j);
      const sums=new Uint8Array(p),dom=new Uint8Array(p);
      for(const a of A)for(const b of A)sums[(a+b)%p]=1;
      for(let i=0;i<p;i++)if(sums[i])for(let j=0;j<p;j++)if(sums[j])dom[mod(i-j,p)]=1;
      const count=dom.reduce((x,y)=>x+y,0), threshold=2*p+10<12*A.length;
      if(count<Math.min(p,4*A.length-3))fail("four-difference lower bound");
      if(threshold&&2*p+1>=3*count)fail("affine extension threshold");
      quad++;if(threshold)eligible++;
      if(p<=11||mask%149===1) {
        const dim=nullity(p,A);spaces++;
        if(threshold&&dim!==2)fail("non-affine surviving sixth-order map");
        if(dim===2)out.affineSpaceDimensionTwo++;
        if(!threshold&&dim>2)out.largerSpacesBelowThreshold++;
      }
    }
    out.quadDomains+=quad;out.aboveThreshold+=eligible;out.sixFreimanSpaces+=spaces;
    out.byPrime.push({p,quad,eligible,spaces});
  }
  const sparse=[0,1,7],dim=nullity(47,sparse);
  if(dim!==3)fail("sparse sixth-Freiman witness");
  const sums=new Map();
  for(let n1=0;n1<=6;n1++)for(let n7=0;n1+n7<=6;n7++){const z=(n1+7*n7)%47;
    if(sums.has(z)&&sums.get(z)!==n7)fail("false sparse witness");sums.set(z,n7);}
  out.sparseWitness={p:47,domain:sparse,values:[0,0,1],sixFreimanDimension:dim,distinctSixfoldSums:sums.size};
  return out;
}
if(typeof module!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(checkActualFreimanRows(),null,2)+"\n");
