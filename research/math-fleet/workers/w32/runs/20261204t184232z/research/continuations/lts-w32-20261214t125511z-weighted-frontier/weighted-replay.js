function replay(old,frontier,fresh){
 const N=(a,b=[0,0])=>{let x=a[0]-b[0],y=a[1]-b[1];return ((2*x-y)**2+3*y*y)/4},mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),bucket=(k,r)=>{let a=Math.floor(k/r),t=k%r;return r*a*(a-1)/2+t*a},pow=(p,e)=>BigInt(p)**BigInt(e);
 function minimum(W,p,roots){let G=Array.from({length:2*p},()=>[]);for(let [x,y] of W){let u=mod(x+roots[0]*y,p),v=p+mod(x+roots[1]*y,p);G[u].push(v);G[v].push(u)}let seen=new Set,dp=new Set(["0,0"]);for(let i=0;i<2*p;i++)if(!seen.has(i)){let Q=[i],l=0,r=0;seen.add(i);for(let j=0;j<Q.length;j++){let x=Q[j];if(x<p)l++;else r++;for(let y of G[x])if(!seen.has(y)){seen.add(y);Q.push(y)}}let nd=new Set(dp);for(let s of dp){let [a,b]=s.split(",").map(Number);nd.add(`${a+l},${b+r}`)}dp=nd}for(let q=1;q<p;q++)if(dp.has(`${q},${p-q}`))return q;return null}
 function splitPart(L){let B=1,a=L;for(let p=2;p*p<=a;p++)while(a%p===0){a/=p;if(p%3===1)B*=p}if(a>1&&a%3===1)B*=a;return B}
 let stats={cases:0,completeEdges:0,minimumWidthChecks:0,pinnedLabels:0,localResidueChecks:0,integerCandidateChecks:0,strictMixedVsUniform:0,strictMixedVsOldMass:0,strictWeightedVsOldMass:0,actualExclusions:0},rows=[],witness=null,weightedWitness=null;
 let configs=old.rows.map(r=>({row:r,tag:"previous",fits:frontier.rows.find(x=>x.n===r.n&&x.si===r.si).fits.filter(x=>x.q<=24)})).concat(fresh.rows.map((r,i)=>({row:r,tag:"new",fits:r.ps.map((p,j)=>({p,q:r.qs[j],roots:r.roots[j],S:r.sets[j][0],T:r.sets[j][1]}))})));
 for(let {row,tag,fits} of configs){
  const {A,B,n}=row,W=A.concat(B),hist=new Map;for(let a of A)for(let b of B){let L=N(a,b);hist.set(L,(hist.get(L)||0)+1)}if(new Set(W.map(a=>a.join(","))).size!==2*n||hist.size!==row.K||[...hist.keys()].reduce(gcd,0)!==1||[...hist.keys()].sort((a,b)=>a-b).join()!==row.palette.join())throw Error("palette");
  if(tag==="new"){for(let j=0;j<fits.length;j++){let f=fits[j],q=minimum(W,f.p,f.roots);if(q!==row.minWidths[j])throw Error("minimum");if(row.activeEdges[j]!==[...hist].reduce((s,[L,e])=>s+(L%f.p===0?e:0),0))throw Error("activity");stats.minimumWidthChecks++}}
  let fs=fits.map(f=>{let {p,q,roots,S,T}=f,sv=new Set(S),tv=new Set(T),iv=new Int32Array(p);iv[1]=1;for(let i=2;i<p;i++)iv[i]=mod(-Math.floor(p/i)*iv[p%i],p);if(S.length!==q||T.length!==q||W.some(([x,y])=>sv.has(mod(x+roots[0]*y,p))===tv.has(mod(x+roots[1]*y,p))))throw Error("fit");return {...f,sv,tv,iv}});
  let before={...stats},limit=Math.min(n,12);
  for(let [pins,targets] of [[A,B],[B,A]])for(let pin of pins){
   let fibers=new Map;for(let b of targets){let L=N(pin,b);fibers.set(L,(fibers.get(L)||0)+1)}
   let loc=fs.map(f=>{let [x,y]=pin,u0=mod(x+f.roots[0]*y,f.p),v0=mod(x+f.roots[1]*y,f.p);return {...f,u0,v0,cache:new Map}});
   for(let [L,k] of fibers){
    stats.pinnedLabels++;let Bsplit=splitPart(L),rp=[];
    for(let f of loc){let {p,q,S,T,sv,tv,iv,u0,v0,cache}=f,l=L%p;if(l===0)continue;let r=cache.get(l);if(r===undefined){r=0;for(let u of S){let d=mod(u-u0,p);if(d&&!tv.has(mod(v0+l*iv[d],p)))r++}for(let v of T){let d=mod(v-v0,p);if(d&&!sv.has(mod(u0+l*iv[d],p)))r++}cache.set(l,r)}if(r<1||r>2*q-1)throw Error("r bound");stats.localResidueChecks++;rp.push({p,q,r})}
    // Previous mass bound 8q, best over all width cutoffs.
    let massCap=n;for(let q of new Set(fs.map(f=>f.q))){let P=rp.filter(f=>f.q<=q).reduce((s,f)=>s*BigInt(f.p),1n);if(P>=pow(Bsplit,q)&&P>=BigInt(n))massCap=Math.min(massCap,8*q)}
    // Weighted analytic bound, optimized over local residue-count prefixes; floats are diagnostics only.
    let analyticCap=n,analyticSubset=null;for(let r0 of new Set(rp.map(f=>f.r))){let J=rp.filter(f=>f.r<=r0),S=J.reduce((s,f)=>s+Math.log(f.p),0),H=J.reduce((s,f)=>s+Math.log(f.p)/f.r,0),den=H-Math.log(Bsplit)/4;if(den>0){let cap=(S+Math.log(n))/den;if(cap<analyticCap){analyticCap=cap;analyticSubset=J}}}
    if(analyticCap+1e-8<k)throw Error("analytic bound");
    let uni=limit+1,mix=limit+1;
    for(let t=2;t<=limit;t++){
     let U=pow(t,t)*pow(Bsplit,Math.floor(t*t/4)),D=1n;for(let f of rp)if(f.r<t)D*=pow(f.p,2*bucket(t,f.r));
     let un=1n;for(let r=1;r<t;r++){let P=rp.filter(f=>f.r<=r).reduce((s,f)=>s*BigInt(f.p),1n);let C=pow(P,2*bucket(t,r));if(C>un)un=C}
     if(un>D)throw Error("dominance");if(D>U&&mix===limit+1)mix=t;if(un>U&&uni===limit+1)uni=t;
     if(t<=k&&D>U)throw Error("actual exclusion");stats.integerCandidateChecks++;
     if(mix<=limit&&uni<=limit)break;
    }
    if(mix<uni){stats.strictMixedVsUniform++;if(!witness||uni-mix>witness.uniformFirstExcluded-witness.mixedFirstExcluded)witness={tag,n,pin,L,k,Bsplit,rp,mixedFirstExcluded:mix,uniformFirstExcluded:uni,ceiling:limit}}
    if(mix<=limit&&mix-1<massCap)stats.strictMixedVsOldMass++;
    if(analyticSubset&&analyticCap+1e-8<massCap){stats.strictWeightedVsOldMass++;if(!weightedWitness||massCap-analyticCap>weightedWitness.massCap-weightedWitness.analyticCap)weightedWitness={tag,n,pin,L,k,Bsplit,massCap,analyticCap,J:analyticSubset}}
   }
  }
  stats.cases++;stats.completeEdges+=n*n;rows.push({tag,n,si:row.si??null,K:row.K,primes:fs.length,strictMixedVsUniform:stats.strictMixedVsUniform-before.strictMixedVsUniform,strictMixedVsOldMass:stats.strictMixedVsOldMass-before.strictMixedVsOldMass,strictWeightedVsOldMass:stats.strictWeightedVsOldMass-before.strictWeightedVsOldMass});
 }
 return {classification:"RESEARCH_ONLY",comparison:"mixed vs optimal uniform local-residue bucket product at t<=12; first exclusion implies cap t-1 by taking subsets. Analytic caps are floating-point diagnostics, not exact certificates.",stats,rows,witness,weightedWitness};
}
const fs=require('fs');console.log(JSON.stringify(replay(...process.argv.slice(2).map(x=>JSON.parse(fs.readFileSync(x,'utf8')))),null,2));
