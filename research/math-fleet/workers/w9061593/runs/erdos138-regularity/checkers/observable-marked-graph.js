"use strict";
function replay() {
 const p=5, Q=p*p,mod=x=>(x%p+p)%p, iadd=(i,j)=>mod(i%p+j%p)+p*mod(Math.floor(i/p)+Math.floor(j/p)),sum=a=>a.reduce((s,x)=>s+x,0n),pow=(a,n)=>a**BigInt(n);
 let rows=0,variable=0,refTests=0,dfour=0,visible=0,nonzero=0,complexSigns=0,weightedJensen=0,drcMoments=0,nontrivialBad=0;
 const E=(v,x,y,z)=>v===0?((x<2)===(y<2)):(v===1?(x+y+z)%5!==0:(x+2*y+3*z)%4!==0);
 const F=(v,x,y,z)=>mod(v===0?(x<2?1:2)*x*y*z+x*z+y*z:x*y*z+x*x*y+2*y*z*z+v*x*y);
 for(let variant=0;variant<3;variant++)for(let first=1;first<=2;first++){
  const all=[],HH=[];
  for(let h=0;h<p;h++){
   const M=Array(p*p).fill(0n),phaseHist=Array.from({length:p},()=>[]);
   for(let z=0;z<p;z++)for(let x=0;x<p;x++)for(let y=0;y<p;y++){
    const X=mod(x+first),Y=mod(y+h);if(!E(variant,x,y,z)||!E(variant,X,y,z)||!E(variant,x,Y,z)||!E(variant,X,Y,z))continue;
    const v=mod(F(variant,X,Y,z)-F(variant,x,Y,z)-F(variant,X,y,z)+F(variant,x,y,z));M[z+p*v]++;phaseHist[z].push(v);}
   all.push(phaseHist);rows++;if(phaseHist.some(a=>new Set(a).size>1))variable++;
   const I=Array.from({length:p*p},(_,i)=>i).filter(i=>M[i]),r=Array(p*p).fill(0n);for(let i of I)for(let j of I)r[iadd(i,j)]+=M[i]*M[j];
   const L=I.filter(i=>M[i]>=2n),V=I.map(i=>M[i]**2n),lm=sum(L.map(i=>M[i])),vm=sum(V);
   if(lm&&vm){const avg=I.map(x=>sum(L.map(i=>M[i]*r[iadd(i,x)])));
    const lhs=vm*sum(I.map((x,n)=>V[n]*avg[n]**2n)),rhs=sum(I.map((x,n)=>V[n]*avg[n]))**2n;
    if(lhs<rhs)throw Error('weighted DRC Jensen');weightedJensen++;
    const cm=I.map(x=>I.map(y=>sum(L.map(i=>M[i]*r[iadd(i,x)]*r[iadd(i,y)]))));
    const flat=cm.flat().slice().sort((a,b)=>a<b?-1:a>b?1:0),cut=flat[Math.floor(flat.length/3)];
    const pbad=[];for(let a=0;a<I.length;a++)for(let b=0;b<I.length;b++)if(cm[a][b]<cut)pbad.push([a,b]);
    let left=0n;for(const i of L)for(const j of L){const Y=I.map((x,n)=>V[n]*r[iadd(i,x)]*r[iadd(j,x)]);
      left+=M[i]*M[j]*sum(pbad.map(([a,b])=>Y[a]*Y[b]));}
    const right=sum(pbad.map(([a,b])=>V[a]*V[b]*cm[a][b]**2n));if(left!==right)throw Error('shared-probe bad-pair moment');
    drcMoments++;if(right)nontrivialBad++;
   }
   const H=Array(p).fill(0n),power=Array.from({length:p},()=>Array(p).fill(0n));
   for(let w0=0;w0<p;w0++)for(let w1=0;w1<p;w1++){
    const wt=M[p*w0]*M[1+p*w1];if(!wt)continue;refTests++;
    const Y=Array(p).fill(0n);for(const x of I){const v=Math.floor(x/p),dist=mod(v-variant),tent=dist===0?2n:(dist===1||dist===p-1?1n:0n);
      Y[x%p]+=M[x]**2n*r[iadd(x,p*w0)]*r[iadd(x,1+p*w1)]*tent;}
    const P=Y.map((v,z)=>v*Y[mod(z+1)]);for(let t=0;t<p;t++)H[t]+=wt*sum(P.map((v,z)=>v*P[mod(z-t)]));
    for(let k=0;k<p;k++)for(let z=0;z<p;z++)for(let y=0;y<p;y++)power[k][mod(k*(y-z))]+=wt*P[z]*P[y];
   }
   for(let k=0;k<p;k++){const hist=Array(p).fill(0n);for(let t=0;t<p;t++)hist[mod(-k*t)]+=H[t];
    const diff=hist.map((x,i)=>x-power[k][i]);if(diff.some(x=>x!==diff[0]))throw Error('exact marked-spectrum second moment');
    dfour++;if(k&&hist.some(x=>x!==hist[0]))nonzero++;}
   HH.push(H);
  }
  // Directly verify autocorrelation positivity of the genuine output phases by raw
  // character exponent histograms after squaring the one-dimensional Fourier transform.
  for(let z=0;z<p;z++)for(let a=0;a<p;a++)for(let k=0;k<p;k++){
    const left=Array(p).fill(0),right=Array(p).fill(0);
    for(let h=0;h<p;h++)for(const v of all[h][z])left[mod(a*v-k*h)]++;
    for(let x=0;x<p;x++){const X=mod(x+first);for(let y=0;y<p;y++)for(let u=0;u<p;u++){
      if(!E(variant,x,y,z)||!E(variant,X,y,z)||!E(variant,x,u,z)||!E(variant,X,u,z))continue;
      const f=(j)=>F(variant,X,j,z)-F(variant,x,j,z);right[mod(a*(f(u)-f(y))-k*(u-y))]++;}}
    if(left.some((v,i)=>v!==right[i]))throw Error('output phase autocorrelation');complexSigns++;
  }
  const denY=2n*BigInt(Q)**2n*(BigInt(p*Q*Q))**2n,denH=BigInt(p*Q*Q)*denY**4n;
  for(let t=0;t<p;t++){// Parseval in h plus Cauchy--Schwarz, checked by integers.
    if(sum(HH.map(H=>H[t]**2n))>denH**2n)throw Error('observed transverse Wiener bound');visible++;}

 }
 if(!variable||!nonzero||!nontrivialBad)throw Error('degenerate marked tests');
 return {genuineRows:rows,multivaluedRows:variable,actualSharedProbeOutputTuples:refTests,exactCyclotomicMixtureIdentities:dfour,
  nonzeroNonconstantMixtures:nonzero,exactTrueOutputAutocorrelations:complexSigns,weightedJensenChecks:weightedJensen,
  exactDependentRandomChoicePairMoments:drcMoments,strictlyNonzeroBadPairMoments:nontrivialBad,integerTransverseNormBounds:visible};
}
if(typeof module!=="undefined")console.log(JSON.stringify(replay(),null,2));
