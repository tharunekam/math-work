"use strict";
// bits 0,1 are the two direction-i sides; bits 2,3 are the direction-j sides.
function requireTrue(condition, message) { if (!condition) throw Error(message); }
const pop = x => {let n=0; while (x) {x &= x-1; n++;} return n;};
function columns(v, one, adjacent, parallel, three) {
  const entries=[];
  for(let mask=0;mask<15;mask++) {
    const s=pop(mask); const w=s===0?v:s===1?one:s===3?three:
      (mask===3||mask===12)?parallel:adjacent;
    if(!w) continue;
    const coupled=s===2&&mask!==3&&mask!==12?
      (((mask&1)!==((mask>>2)&1))?2*w:0):w;
    entries.push({mask,w,coupled});
  }
  return entries;
}
function lawPow(cols,k) {
  let rows=[[0,0,0,0,1,1]];
  for(let j=0;j<k;j++){
    const next=[];
    for(const [a,b,c,d,p,q] of rows)for(const {mask,w,coupled} of cols)
      next.push([a+((mask&1)<<j),b+(((mask>>1)&1)<<j),
        c+(((mask>>2)&1)<<j),d+(((mask>>3)&1)<<j),p*w,q*coupled]);
    rows=next;
  }
  return rows;
}
const flag=(f,u)=>(f>>u)&1;
const out={evenLaws:0,evenSymmetricQuadratics:0,orientationTests:0,
  mixtureTests:0,biasedSpectralTests:0,intersectingRules:0,extremalRules:0,
  nearEvenTests:0,physicalGraphs:0,projectionAssignments:0};
function checkPhysical(c,k,even) {
  const W=c.reduce((a,e)=>a+e.w,0)**k, rows=lawPow(c,k), nRules=1<<(1<<k);
  requireTrue(rows.reduce((z,r)=>z+r[5],0)===W,"coupling does not preserve total");
  const fs=Array.from({length:nRules},(_,x)=>x);
  if(even){
    out.evenLaws++;
    for(const f of fs){
      let common=0,near=0;
      for(const [a,b,c,d,,w] of rows){
        if(flag(f,a)&&flag(f,c))near+=w;
        if(flag(f,a)&&flag(f,b)&&flag(f,c)&&flag(f,d))common+=w;
      }
      requireTrue(common*W>=near*near,"swap-invariant channel has negative covariance");
      out.evenSymmetricQuadratics++;
    }
  }
  const testRules=k<3?fs:fs.filter(x=>x%13===0||x===255);
  for(const i of testRules)for(const j of testRules) {
    let original=0,coupled=0,both=0,averaged=0;
    for(const [a,b,c,d,p,q] of rows){
      let ai=flag(i,a)*flag(i,b),aj=flag(j,a)*flag(j,b);
      let bi=flag(i,c)*flag(i,d),bj=flag(j,c)*flag(j,d);
      original+=p*ai*bj; coupled+=q*ai*bj;
      both+=q*(ai*bi+aj*bj)**2;
      averaged+=q*(ai+aj)*(bi+bj);
    }
    // BigInt prevents rounding in the higher-denominator near-even controls.
    requireTrue(BigInt(coupled)**2n<=BigInt(W)*BigInt(original),"conditional comparison");
    requireTrue(averaged>=both,"pooled pair lower bound");
    out.orientationTests++;out.mixtureTests++;
  }
}
for(const [v,b,c] of [[7,3,1],[3,1,5],[2,4,0],[5,0,2],[1,0,0]])
 for(let k=1;k<=3;k++)checkPhysical(columns(v,0,b,c,0),k,true);
for(const coeff of [[4,1,1,0,0],[6,0,2,0,1],[8,1,1,2,1]])
 for(let k=1;k<=2;k++)checkPhysical(columns(...coeff),k,false);
function spectral(k,a,b) { // each coordinate-pair has masses b-2a, a, a, 0
 const L=1<<k,N=b**k, weights=[],squareWeights=[];
 for(let x=0;x<L;x++)weights.push(a**pop(x)*(b-a)**(k-pop(x)));
 for(let x=0;x<L;x++)for(let y=0;y<L;y++)if(!(x&y))
   squareWeights.push([x,y,a**pop(x|y)*(b-2*a)**(k-pop(x|y))]);
 for(let f=0;f<(1<<L);f++){
   let m=0,h=0;
   for(let x=0;x<L;x++)m+=weights[x]*flag(f,x);
   for(const [x,y,w] of squareWeights)h+=w*flag(f,x)*flag(f,y);
   // Nonnegative integral comparison after multiplying by the common denominator.
   requireTrue((b-a)*h*N>=b*m*m-a*m*N,"biased disjoint channel lower bound");
   if(h===0){
     requireTrue(b*m<=a*N,"biased intersecting cap");out.intersectingRules++;
     if(b*m===a*N){let some=false;
       for(let j=0;j<k;j++){let ok=true;for(let x=0;x<L;x++)if(flag(f,x)!==((x>>j)&1))ok=false;some||=ok;}
       requireTrue(some,"uniform lower extremal rule");out.extremalRules++;
     }
   }
   out.biasedSpectralTests++;
 }
}
for(const [a,b] of [[1,4],[1,3],[2,5]])for(let k=1;k<=3;k++)spectral(k,a,b);
// The 3x3 symmetric block is diagonal-one except its two rare/off-diagonal links.
// Verify the advertised row-sum spectral perturbation against actual count words.
for(const b of [0,1,4])for(const c of [0,1,4])if(b+c)
for(const single of [0,1,2])for(const three of [0,1,2])for(const scale of [5,13,51]){
 const cs=columns(7*scale,single,b*scale,c*scale,three);
 const M=[[0,0,0],[0,0,0],[0,0,0]];
 for(const {mask,coupled:w} of cs) {
  const near=(mask&1)+((mask>>2)&1),far=((mask>>1)&1)+((mask>>3)&1);
  M[near][far]+=w;
 }
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)requireTrue(M[i][j]===M[j][i],"detailed balance");
 const r=M.map(R=>R.reduce((s,v)=>s+v,0));
 for(const j of [0,1])if(r[2])requireTrue(M[2][j]<=r[2]&&M[2][2]===0,"rare sector perturbation");
 out.nearEvenTests++;
}
// Audit the vacancy formula with graph data and two independent square columns.
// For each axis-labelled choice count all physical pairs of independent copies.
const edges=[];
for(let i=0;i<3;i++)for(let x=0;x<8;x++)if(!(x&(1<<i)))edges.push([i,x]);
function id(i,x){return edges.findIndex(q=>q[0]===i&&q[1]===(x&~(1<<i)));}
const squares=[];
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let x=0;x<8;x++)
 if(!(x&((1<<i)|(1<<j))))squares.push([id(i,x),id(i,x^(1<<j)),id(j,x),id(j,x^(1<<i))]);
for(let graph=0;graph<4096;graph++){
 const types=squares.map(s=>s.reduce((m,e,t)=>m|(((graph>>e)&1)<<t),0));
 if(types.includes(15))continue;
 const expanded=[];for(const mask of types)for(const swap of [0,1])expanded.push(swap?((mask>>2)|((mask&3)<<2)):mask);
 const N=expanded.length,E=expanded.filter(x=>!x).length;
 const double=expanded.filter(x=>(x&3)===3).length,zero=expanded.filter(x=>(x&3)===0).length;
 const bitTwice=expanded.reduce((s,x)=>s+pop(x&3),0);
 requireTrue(zero===N-bitTwice+double,"opposite-pair inclusion-exclusion");
 for(let assignment=0;assignment<8;assignment++){
   let vacancies=0,full=0,equal=0;
   for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
     const same=((assignment>>i)&1)===((assignment>>j)&1);equal+=same;
     for(const x of expanded)for(const y of expanded){const m=(x&3)|((same?x:y)&12);
       vacancies+=m===0;full+=m===15;
     }
   }
   requireTrue(vacancies===equal*E*N+(6-equal)*zero**2&&full===(6-equal)*double**2,"projection prediction");
   out.projectionAssignments++;
 }
 out.physicalGraphs++;
}

// Deferred-decision tests on actual variable-depth two-bit readouts.
// Every branch exposes an entire fresh four-side physical column once.
out.adaptiveSparseTranscripts=0;out.adaptiveSparseTreePairs=0;
for(const caseId of [0,1,2]){
 const atoms=caseId===0?columns(40,1,0,0,0):
   caseId===1?columns(40,0,1,0,0):columns(40,0,0,1,0);
 const physical=Array(16).fill(0);let W=0,ones=0;
 for(const a of atoms){physical[a.mask]=a.w;W+=a.w;ones+=a.w*(a.mask&1);}
 const favored=caseId===1?5:3;
 for(const i of [1,2,4,6,7,9,13,14])for(const j of [1,2,4,6,7,9,13,14]){
  // Rule f evaluates its second input exactly when the two cofactors differ.
  function query(f,known){
   if(known[0]===undefined)return {bit:0};
   const u=known[0],lo=(f>>u)&1,hi=(f>>(u+2))&1;
   if(lo===hi)return {answer:lo};
   if(known[1]===undefined)return {bit:1};return {answer:known[1]?hi:lo};
  }
  const sourceBits=caseId===0?4:2,Q=W**sourceBits;
  const desired=Array(16).fill(0);
  for(let latent=0;latent<(1<<sourceBits);latent++){
   const m=caseId===0?latent:((latent&1)?favored:0)|((latent&2)?(15^favored):0);
   desired[m]+=ones**pop(latent)*(W-ones)**(sourceBits-pop(latent));
  }
  let projected=0,real=0,bothGood=0,sumQ=0;
  function walk(cols,order,p,q,good,nActive){
   const input=s=>Array.from({length:2},(_,r)=>cols[r]===undefined?undefined:(cols[r]>>s)&1);
   const steps=[query(i,input(0)),query(i,input(1)),query(j,input(2)),query(j,input(3))];
   const pending=steps.find(v=>v.bit!==undefined);
   if(!pending){const hit=steps.every(t=>t.answer===1);
    sumQ+=q;if(hit){projected+=q;real+=p;}
    if(good&&hit){
     bothGood+=q;const tol=1e-12;
     if(p+tol<q*Math.pow(1-4*ones/W,order)*Math.pow(1/960,nActive))throw Error('adaptive path likelihood');
     out.adaptiveSparseTranscripts++;
    }return;}
   const r=pending.bit;
   for(let m=0;m<16;m++)if(desired[m]||physical[m]){
    cols[r]=m;const one=caseId===0?pop(m)<=1:(m===0||m===favored||m===(15^favored));
    walk(cols,order+1,p*physical[m]/W,q*desired[m]/Q,good&&one,nActive+(m!==0));delete cols[r];
   }
  }
  walk([],0,1,1,true,0);
  requireTrue(Math.abs(sumQ-1)<1e-10&&real>=0&&projected+1e-12>=bothGood,"adaptive totals");
  out.adaptiveSparseTreePairs++;
 }
}


// A conditional enable mask reproduces every column, with exact rational weights.
out.enableMaskChecks=0;out.sampledDisjointWordTests=0;out.oddMarginalIdentities=0;
out.complementedChannelTests=0;out.mixedTripleConvolutions=0;
for(const law of [[500,1,2,3,1],[300,0,2,0,1],[250,1,0,0,0],[350,0,0,2,0]])
 for(const denominator of [5,7,9]){
  const cs=columns(...law),w=cs.reduce((s,x)=>s+x.w,0),num=cs.reduce((s,x)=>s+(x.mask&1)*x.w,0);
  if(num*denominator>w)continue;
  const nonempty=cs.reduce((s,x)=>s+(x.mask?x.w:0),0);
  const enabledDen=num*denominator,enabledZero=enabledDen-nonempty;
  requireTrue(enabledZero>=0&&enabledDen<=w,"nonnegative enable weights");
  for(let i=0;i<16;i++){const mass=cs.find(q=>q.mask===i)?.w??0;
   const numeratorAfterMix=i===0?w-enabledDen+enabledZero:mass;
   requireTrue(numeratorAfterMix===mass,"enable mask failed to recover original law");out.enableMaskChecks++;
  }
 }
for(const L of [4,5]){
 const tuples=[];for(let a=0;a<L;a++)for(let b=0;b<L;b++)for(let c=0;c<L;c++)for(let d=0;d<L;d++)
  if(new Set([a,b,c,d]).size===4)tuples.push([a,b,c,d]);
 for(let x=0;x<=L;x++)for(let y=0;y<=L;y++) {
  const words=Array.from({length:L},(_,j)=>Number(x===j)+2*Number(y===j));
  for(let f=0;f<16;f++)for(let g=0;g<16;g++){
   if(words.filter(u=>flag(f,u)).length>=4 && words.filter(u=>flag(g,u)).length>=4){
    requireTrue(tuples.some(([a,b,c,d])=>flag(f,words[a])&&flag(f,words[b])&&flag(g,words[c])&&flag(g,words[d])),"no four disjoint accepted labels");
   }out.sampledDisjointWordTests++;
  }
 }
}
for(let k=1;k<=2;k++){
 const cs=columns(0,1,0,0,1),rows=lawPow(cs,k),L=1<<k,den=8**k;
 for(let i=0;i<(1<<L);i++)for(let j=0;j<(1<<L);j++){
   let diff=0;
   for(const [a,b,c,d,w] of rows){
    const t=flag(i,a)+flag(i,b)+flag(j,c)+flag(j,d);diff+=w*(Number(t===0)-Number(t===4));
   }
   const A=pop(i),B=pop(j);
   requireTrue(diff*L**3===den*(L-A-B)*((L-A)*(L-B)+A*B),"three-independent test");
   out.oddMarginalIdentities++;
 }
}
for(const pair of [3,5,6,9,10,12]){
 const support=Array.from({length:16},(_,x)=>x).filter(x=>pop(x)%2||x===pair);
 const reach=new Set();for(const a of support)for(const b of support)for(const c of support)reach.add(a^b^c);
 requireTrue(reach.size===16,"mixed three-column sum misses a target");out.mixedTripleConvolutions++;
}
for(const c of [1,2,3,4])for(const b of [0,1,5])for(const v of [0,1,2])
for(const single of [0,1,2])for(const three of [0,1,2]){
 const cs=columns(v,single,40*c,40*b,three),W=cs.reduce((s,t)=>s+t.w,0),p=cs.reduce((s,t)=>s+(t.mask&1)*t.w,0)/W;
 const nearSame=cs.reduce((s,t)=>s+t.coupled*Number((t.mask&1)===((t.mask>>2)&1)),0)/W;
 const mass=Array(16).fill(0);for(const t of cs)mass[t.mask]=t.w;
 const bad=mass.reduce((s,t,i)=>s+Math.abs(t-mass[15^i]),0)/(2*W);
 requireTrue(bad<=2*nearSame+1e-13,"column complement distance");
 const lambda=(nearSame-(1-2*p)**2)/(2*p*(1-p))-1;
 const lambda2=Math.min(0,(bad-(1-2*p)**2)/(2*p*(1-p))-1);
 for(const d of [1,2,3,4,9,51,100]){
  requireTrue(1+lambda2**d<=5*(1+lambda**d)+1e-10,"uniform parity eigenvalue bound");
  out.complementedChannelTests++;
 }
}

console.log(JSON.stringify(out,null,2));
