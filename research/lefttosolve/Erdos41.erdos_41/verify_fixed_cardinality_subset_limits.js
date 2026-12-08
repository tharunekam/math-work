"use strict";
// Exact integer regression for FixedCardinalitySubsetLimits.md.
// The Fourier estimates and asymptotic local limits are written mathematics, not finite tests.
function regression(){
  let stats={rows:0,tripleWords:0,subsetMasks:0,subsetAtoms:0,complementAtoms:0,varianceChecks:0,conditionalCases:0,conditionalAtoms:0,conditionalNonSingletonAtoms:0,orderedAtoms:0,repeatNonzero:0,sixthMomentChecks:0,binomialModeChecks:0,binomialChebyshevChecks:0,metricTriangleChecks:0};
  let state=4821267;
  function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n}
  function ck(b,m){if(!b)throw Error(m)}
  function inc(map,k,v=1n){map.set(k,(map.get(k)||0n)+v)}
  function choose(n,k){if(k<0||k>n)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r}
  function fact(k){let r=1n;for(let i=2;i<=k;i++)r*=BigInt(i);return r}
  function donor(p){let B=3*p;return Array.from({length:p},(_,x)=>1+x+B*(x*x%p)+B*B*(x*x*x%p)).sort((a,b)=>a-b)}
  function verifyB3(A){let S=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let v=A[i]+A[j]+A[k];ck(!S.has(v),"B3");S.add(v);stats.tripleWords++}}
  function subsetDP(A){let D=Array.from({length:A.length+1},()=>new Map());D[0].set(0,1n);let k=0;for(let a of A){k++;for(let j=k;j>=1;j--)for(let [s,c] of D[j-1])inc(D[j],s+a,c)}return D}
  function exactSubsetTests(A){verifyB3(A);stats.rows++;let n=A.length,D=subsetDP(A),E=Array.from({length:n+1},()=>new Map());let sums=new Int32Array(1<<n),sizes=new Uint8Array(1<<n);for(let mask=1;mask<(1<<n);mask++){let bit=mask&-mask,prev=mask^bit,i=31-Math.clz32(bit);sums[mask]=sums[prev]+A[i];sizes[mask]=sizes[prev]+1}for(let m=0;m<(1<<n);m++){inc(E[sizes[m]],sums[m]);stats.subsetMasks++}
    let tot=A.reduce((x,y)=>x+y,0),sumSq=A.reduce((x,y)=>x+BigInt(y)*BigInt(y),0n),T=BigInt(tot),N=BigInt(n);
    for(let k=0;k<=n;k++){let mass=0n,first=0n,second=0n;ck(D[k].size===E[k].size,"DP support");for(let [s,c] of E[k]){ck(D[k].get(s)===c,"DP count");ck(D[n-k].get(tot-s)===c,"complement");stats.subsetAtoms++;stats.complementAtoms++;mass+=c;first+=BigInt(s)*c;second+=BigInt(s)*BigInt(s)*c}
      let C=choose(n,k),K=BigInt(k);ck(mass===C,"slice mass");ck(N*first===C*K*T,"slice mean");ck((N*N*second-C*K*K*T*T)*(N-1n)===C*K*(N-K)*(N*sumSq-T*T),"slice variance");stats.varianceChecks++;
    }
    for(let rep=0;rep<8;rep++){let k=1+rand(n-1),f=rand(Math.min(3,k)+1),g=rand(Math.min(3,n-k)+1),indices=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rand(i+1);[indices[i],indices[j]]=[indices[j],indices[i]]}let P=0,Q=0,shift=0;for(let i=0;i<f;i++){P|=1<<indices[i];shift+=A[indices[i]]}for(let i=f;i<f+g;i++)Q|=1<<indices[i];let B=A.filter((_,i)=>!((P|Q)&(1<<i))),R=subsetDP(B)[k-f],H=new Map();for(let m=0;m<(1<<n);m++)if(sizes[m]===k&&(m&P)===P&&!(m&Q))inc(H,sums[m]);ck(H.size===R.size,"conditional support");let mass=0n;for(let [s,c] of H){ck(c===R.get(s-shift),"conditional exact fibre");ck(c<=D[k].get(s),"conditional <= total");mass+=c;stats.conditionalAtoms++;if(D[k].get(s)>1n)stats.conditionalNonSingletonAtoms++}ck(mass===choose(n-f-g,k-f),"conditional normalization");stats.conditionalCases++}
  }
  for(let p of [5,7,11,13,17]){let A=donor(p);exactSubsetTests(A);if(p<=13)exactSubsetTests(A.map(x=>3*x+17));if(p>=11){let B=A.filter((_,i)=>i%3!==1);exactSubsetTests(B)}}
  for(let p of [5,7]){let A=donor(p),n=A.length,D=subsetDP(A),R=[new Map([[0,1n]])];for(let k=1;k<=10;k++){let M=new Map();for(let [s,c] of R[k-1])for(let a of A)inc(M,s+a,c);R.push(M);if(k>=3){let repeatBound=new Map();for(let [s,c] of R[k-2])for(let a of A)inc(repeatBound,s+2*a,c);for(let [s,c] of M){let distinct=(D[k]?.get(s)||0n)*fact(k),bad=c-distinct;ck(bad>=0n&&bad<=choose(k,2)*(repeatBound.get(s)||0n),"repeat union");stats.orderedAtoms++;if(bad>0n)stats.repeatNonzero++}}
    if(k===3){let energy=0n;for(let c of M.values())energy+=c*c;let N=BigInt(n);ck(energy===6n*N**3n-9n*N**2n+4n*N,"sixth energy");stats.sixthMomentChecks++}}
  }
  for(let n=4;n<=100;n++)for(let k=1;k<n;k++){let N=BigInt(n),K=BigInt(k),L=N-K,weights=[],total=0n;for(let j=0;j<=n;j++){let w=choose(n,j)*K**BigInt(j)*L**BigInt(n-j);weights.push(w);total+=w}ck(total===N**N,"binomial weights");ck(weights.every(w=>w<=weights[k]),"mode");stats.binomialModeChecks++;let near=0n;for(let j=0;j<=n;j++)if(BigInt(j-k)**2n*N<=4n*K*L)near+=weights[j];ck(4n*near>=3n*total,"Chebyshev");stats.binomialChebyshevChecks++}
  for(let p of [101,127,251]){let A=donor(7);let d=[];for(let x=0;x<p;x++){let v=0n;for(let a of A)for(let b of A){let y=((a-b)*x%p+p)%p;y=Math.min(y,p-y);v+=BigInt(y*y)}d.push(v)}for(let i=0;i<1000;i++){let x=rand(p),y=rand(p),u=d[x],v=d[y],w=d[(x+y)%p],z=w-u-v;ck(z<=0n||z*z<=4n*u*v,"torus residue metric");stats.metricTriangleChecks++}}
  return stats
}
console.log(JSON.stringify(regression()));
