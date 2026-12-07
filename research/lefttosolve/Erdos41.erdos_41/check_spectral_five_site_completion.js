/* Exact finite tests for the deterministic five-site completion bound. */
const {fieldChart}=require('./verify_bose_four_difference_fibres');
function requireTrue(ok,why){if(!ok)throw Error(why)}
function audit(row,M,meshes) {
  const n=row.length,mod=x=>(x%M+M)%M,sites=new Set(row);
  const counts=new Uint32Array(M),triples=new Uint16Array(M),degrees=new Uint32Array(M*n);
  let diagonalMax=0,fullTripleClasses=0;
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
    const y=mod(row[i]+row[j]+row[k]);requireTrue(!triples[y],'modular triple collision');
    triples[y]++;fullTripleClasses++;
  }
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++)
    for(let a=0;a<n;a++)for(let b=0;b<n;b++){
      const x=mod(row[i]+row[j]+row[k]-row[a]-row[b]);counts[x]++;
      if(sites.has(x))continue;
      for(const id of new Set([i,j,k,a,b]))degrees[x*n+id]++;
    }
  for(let x=0;x<M;x++)for(let i=0;i<n;i++)diagonalMax=Math.max(diagonalMax,degrees[x*n+i]);
  requireTrue(diagonalMax<=24*n,'pointwise incidence');
  let outsideZero=0;for(let x=0;x<M;x++)if(!sites.has(x)&&!counts[x])outsideZero++;
  const checks=[];
  for(const k of meshes){
    requireTrue(M%k===0,'quotient');const h=M/k,totals=new Uint32Array(k);
    for(let x=0;x<M;x++)totals[x%k]+=counts[x];
    let residual=0n,raw=0n,coarse=0n;
    for(let x=0;x<M;x++){
      const r=BigInt(counts[x])*BigInt(h),g=BigInt(totals[x%k]);residual+=(r-g)**2n;
      raw+=r*r;coarse+=g*g;
    }
    requireTrue(raw===residual+coarse,'orthogonal projection');
    for(const lost of [[],[0],[1,2]]){
      const erased=new Set(lost),survivors=row.filter((_,i)=>!erased.has(i));
      const survivingWitness=new Uint8Array(M);
      for(const a of survivors)for(const b of survivors)for(const c of survivors)
        for(const u of survivors)for(const v of survivors)survivingWitness[mod(a+b+c-u-v)]=1;
      let lower=0n, candidates=0,maxErased=0;
      for(let x=0;x<M;x++){
        if(sites.has(x)||survivingWitness[x])continue;
        candidates++;maxErased=Math.max(maxErased,counts[x]);
        requireTrue(counts[x]<=24*n*lost.length,'deletion budget');
        const score=BigInt(totals[x%k])-BigInt(24*n*lost.length*h);
        if(score>0n)lower+=score**2n;
      }
      requireTrue(lower<=residual,'spectral completion bound');
      checks.push({quotient:k,deleted:lost.length,zeroWitnessExteriorCandidates:candidates,
        maximumDestroyedPresentations:maxErased,lowerNumerator:String(lower),residualNumerator:String(residual)});
    }
  }
  return {sites:n,period:M,verifiedTripleClasses:fullTripleClasses,orderedFiveTuples:n**5,
    exteriorZeroCoverage:outsideZero,largestExteriorSiteDegree:diagonalMax,checks};
}
const b=fieldChart(11,3),g=fieldChart(13,3),ordinary=[0,1,4,13,32,71];
console.log(JSON.stringify([audit(b.logs,b.period,[1,7,19]),audit(g.logs,g.period,[1,9,61]),
  audit(ordinary,240,[1,3,8,12])],null,2));
