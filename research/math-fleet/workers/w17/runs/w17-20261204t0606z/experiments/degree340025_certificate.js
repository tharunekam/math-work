// Exact BigInt certificate for the complete degree <= 13601/40000 stability cover.
// Integer products for tensors, polynomial coefficients, and all checks use BigInt.
const W = [[-63,21,21,-7,21,105,21,21,9,21,21,9,21,21,21,21],[63,35,63,63,35,63,35,63,51,51,49,51,51,49,63,63],[63,63,35,63,63,-21,63,35,51,51,49,51,51,49,63,63],[-21,63,63,35,63,63,35,63,51,51,49,51,51,49,63,63],[63,35,63,63,35,63,63,35,51,51,49,51,51,49,63,63],[105,21,-7,21,21,-63,21,21,21,9,21,21,9,21,21,21],[63,35,63,35,63,63,35,63,51,51,49,51,51,49,63,63],[63,63,35,63,35,63,63,35,51,51,49,51,51,49,63,63],[63,119,119,119,119,147,119,119,111,123,119,123,123,119,63,147],[147,119,119,119,119,63,119,119,123,111,119,123,123,119,147,63],[126,98,98,98,98,126,98,98,102,102,98,102,102,112,42,126],[63,119,119,119,119,147,119,119,123,123,119,111,123,119,147,63],[147,119,119,119,119,63,119,119,123,123,119,123,111,119,63,147],[126,98,98,98,98,126,98,98,102,102,112,102,102,98,126,42],[21,21,21,21,21,21,21,21,9,21,7,21,9,21,-63,105],[21,21,21,21,21,21,21,21,21,9,21,9,21,7,105,-63]].map(r => r.map(BigInt));
const edges = [[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[6,13],[7,10],[7,13],[8,9],[8,13],[8,14],[9,10],[9,15],[10,11],[10,14],[11,12],[11,15],[12,13],[12,14],[13,15],[14,15]];
const a = [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1].map(BigInt);
const ae = [1,3,1,1,3,1,3,3,5,5,6,5,5,6,1,1].map(BigInt);
const K = 1206576n, L = 1778112n, den0 = 1050n ** 3n, denNew = 1680000n;
const bit = b => b ? 1n : 0n;
const diff = i => bit(i === 0) - bit(i === 5);
const outside = i => bit(i !== 0 && i !== 5);
const outsideFace = (v,i) => bit(i !== v && i !== 14 && i !== 15);
const A = i => 336n + 168n*bit(i===0), B = i => 336n + 168n*bit(i===5);
const R = i => W[10][i]+W[13][i];
const ell = i => [0,5].includes(i) ? 1778112n : [8,9,11,12].includes(i) ? 169344n : 0n;
const T0 = (i,j,k) => 88200n*R(i)
 - A(i)*(W[10][j]*W[11][k]+W[13][j]*W[8][k])
 - B(i)*(W[10][j]*W[9][k]+W[13][j]*W[12][k]);
const C2 = (i,j,k) => T0(i,j,k)-diff(i)*diff(j)*ell(k)
 - K*outside(i)-K*diff(i)*diff(j)*outside(k);
const Wnew = W.map((row,i)=>row.map(x=>1631n*x-525n*a[i]));
const Anew = i=>537516n+274008n*bit(i===0);
const Bnew = i=>537516n+274008n*bit(i===5);
const Rnew = i=>Wnew[10][i]+Wnew[13][i];
const TD = (i,j,k)=>225792000000n*Rnew(i)
 - Anew(i)*(Wnew[10][j]*Wnew[11][k]+Wnew[13][j]*Wnew[8][k])
 - Bnew(i)*(Wnew[10][j]*Wnew[9][k]+Wnew[13][j]*Wnew[12][k]);
const perturb = (i,j,k)=>TD(i,j,k)-4096000000n*T0(i,j,k)+237081600000000n;
const six=(i,j,k)=>[[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]];
function audit(f) {
 let min=null,max=null,zeros=0,negative=0;
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)for(let k=0;k<16;k++) {
  const n=six(i,j,k).reduce((s,ijk)=>s+f(...ijk),0n);
  if(min===null||n<min)min=n;if(max===null||n>max)max=n;
  if(n===0n)zeros++;if(n<0n)negative++;
 }
 return {orderedTriples:4096,min,max,zeros,negative};
}
function requireCheck(ok,msg){if(!ok)throw new Error(msg);}
const stability=audit(C2),perturbation=audit(perturb);
requireCheck(stability.negative===0,"stability tensor negative");
requireCheck(perturbation.negative===0,"perturbation tensor negative");
requireCheck(K*20000n > den0*20n,"t<1/20 bound");
requireCheck(L*19n*20000n > den0*500n,"r^2<1/25 bound");
const slope=[-2,0,1,-1,0,2,0,0,-1,1,0,-1,1,0,0,0].map(BigInt);
const dev=[0,0,1,1,0,0,0,0,1,1,0,1,1,0,2,2].map(BigInt);
const deriv10=[154,90,0,0,90,154,90,90,0,0,180,0,0,180,61,61].map(BigInt);
const coreOffset=[4,3,20,20,3,4,3,3,20,20,5,20,20,5,42,42].map(BigInt);
const abs=x=>x<0n?-x:x;
for(let i=0;i<16;i++){
 for(let j=0;j<16;j++)requireCheck(W[i][j] <= 21n*ae[i]+42n*slope[i]*diff(j)+42n*dev[i]*outside(j),"core coordinate bound");
 requireCheck(31n*(10n*ae[i]+4n*abs(slope[i])+dev[i])-250n*a[i]<=2n*deriv10[i],"core derivative bound");
 requireCheck(800n*dev[i]+deriv10[i]<=40n*coreOffset[i],"core cap rounding");
}
const faceBase=[1,3,3,3,3,1,3,3,5,5,4,5,5,4,1,1].map(BigInt);
const faceHub=[0,0,0,0,0,0,0,0,-2,2,-2,2,-2,2,-4,4].map(BigInt);
const face0=[-4,0,0,-4,0,4,0,0,-2,2,2,-2,2,2,0,0].map(BigInt);
const face5=[4,0,-4,0,0,-4,0,0,2,-2,2,2,-2,2,0,0].map(BigInt);
const faceDev=[4,0,0,0,0,0,0,0,2,1,2,2,1,2,0,0].map(BigInt);
const derivGlobal=[65,9,9,9,9,65,9,9,21,21,18,21,21,18,65,65].map(BigInt);
const faceOffset=[35,3,3,3,3,17,3,3,15,10,14,15,10,14,17,17].map(BigInt);
const perm=[5,4,3,2,1,0,7,6,9,8,13,12,11,10,15,14];
for(let i=0;i<16;i++){
 for(let j=0;j<16;j++){
  requireCheck(775n*W[i][j]-13125n*a[i]<=1050n*derivGlobal[i],"global derivative bound");
  requireCheck(W[i][j]<=21n*(faceBase[i]+face0[i]*bit(j===0)+faceHub[i]*(bit(j===14)-bit(j===15))+faceDev[i]*outsideFace(0,j)),"face0 coordinate bound");
  requireCheck(W[i][j]<=21n*(faceBase[i]+face5[i]*bit(j===5)+faceHub[i]*(bit(j===14)-bit(j===15))+faceDev[perm[i]]*outsideFace(5,j)),"face5 coordinate bound");
 }
 requireCheck(75n*faceDev[i]+4n*derivGlobal[i]<=16n*faceOffset[i],"face0 cap rounding");
 requireCheck(75n*faceDev[perm[i]]+4n*derivGlobal[i]<=16n*faceOffset[perm[i]],"face5 cap rounding");
 requireCheck(2n*Rnew(i)-Anew(i)+2100n>=89600n*outsideFace(0,i),"capacity0 coefficient bound");
 requireCheck(2n*Rnew(i)-Bnew(i)+2100n>=89600n*outsideFace(5,i),"capacity5 coefficient bound");
}
function polynomial(vectors,mask) {
 const p={};
 for(let r=0;r<vectors.length;r++)for(let s=r;s<vectors.length;s++){
  let c=0n;
  for(const[i,j]of edges)if(((mask>>i)&1)===((mask>>j)&1))
   c+=2n*(r===s?vectors[r][i]*vectors[s][j]:vectors[r][i]*vectors[s][j]+vectors[s][i]*vectors[r][j]);
  p[String(r)+String(s)]=c;
 }
 return p;
}
const sum=v=>v.reduce((s,x)=>s+x,0n);
const sumMask=(v,m)=>v.reduce((s,x,i)=>s+(((m>>i)&1)?x:0n),0n);
function row(v,mask,j) {
 let d=0n;
 for(const[x,y]of edges){const z=x===j?y:y===j?x:-1;if(z>=0)d+=((mask>>z)&1)?v[z]:-v[z];}
 return d;
}
const coreB=ae.map((x,i)=>200n*x+coreOffset[i]),coreC=slope.map(x=>400n*x);
const coreI=27271, coreJ=38264,corePoly=polynomial([coreB,coreC],coreI);
requireCheck(sum(coreB)===10234n&&sum(coreC)===0n,"core cap total");
requireCheck(sumMask(coreB,coreI)===5117n&&sumMask(coreC,coreI)===-400n,"core I cap mass");
requireCheck(sumMask(coreB,coreJ)===5117n&&sumMask(coreC,coreJ)===400n,"core J cap mass");
requireCheck(row(coreB,coreI,6)===603n&&row(coreC,coreI,6)===800n,"core pivot I");
requireCheck(row(coreB,coreJ,7)===603n&&row(coreC,coreJ,7)===-800n,"core pivot J");
requireCheck(corePoly["00"]===7627260n&&corePoly["01"]===0n&&corePoly["11"]===640000n,"core energy polynomial");
const corePairBound=7627260n+640000n/25n+2n*197n*763n;
requireCheck(corePairBound===7953482n&&corePairBound<8000000n,"core energy bound");
requireCheck(603n-234n>=197n,"core feasibility");
const faces=[];
for(const[v,sl,off,mask,jI,jJ]of[[0,face0,faceOffset,11576,1,4],[5,face5,faceOffset.map((_,i)=>faceOffset[perm[i]]),13831,4,1]]){
 const b=faceBase.map((x,i)=>200n*x+off[i]),s=sl.map(x=>200n*x),h=faceHub.map(x=>200n*x),comp=65535-mask;
 const q=polynomial([b,s,h],mask);
 requireCheck(sum(b)===10182n&&sum(s)===0n&&sum(h)===0n,"face total");
 requireCheck(sumMask(b,mask)===5081n&&sumMask(b,comp)===5101n,"face mass");
 requireCheck(sumMask(s,mask)===0n&&sumMask(h,mask)===0n,"face parameter masses");
 requireCheck(row(b,mask,jI)===2247n&&row(s,mask,jI)===0n&&row(h,mask,jI)===0n,"face I pivot");
 requireCheck(row(b,comp,jJ)===3461n&&row(s,comp,jJ)===0n&&row(h,comp,jJ)===0n,"face J pivot");
 requireCheck(q["00"]===6457352n&&q["01"]===668800n&&q["02"]===0n&&q["11"]===-640000n&&q["12"]===0n&&q["22"]===-640000n,"face energy polynomial");
 const pairI=6457352n+668800n+2n*101n*2247n,pairJ=6457352n+668800n+2n*81n*3461n;
 requireCheck(pairI<8000000n&&pairJ===7686834n&&pairJ<8000000n,"face pair bound");
 requireCheck(b[jI]-182n>=101n&&b[jJ]-182n>=81n,"face feasibility");
 faces.push({vertex:v,mask,complement:comp,pivotI:jI,pivotJ:jJ,baseNumerator:b,slopeNumerator:s,hubNumerator:h,energyPolynomial:q,pairBoundNumerator:pairJ,denominator:100000000n});
}
const result={
 degreeBound:{numerator:13601,denominator:40000},
 stability,perturbation,
 F0LowerBound:{t:[114,109375],qTimesRSquared:[24,15625]},
 FDErrorBound:[1,20000],
 badPolynomialRegion:{outsideCoreEdge:[1,20],absoluteCoreDifference:[1,5]},
 badCapacityRegion:{outsideRespectiveFace:[3,128]},
 coreCap:{baseNumerator:coreB,slopeNumerator:coreC,denominator:10000,parameterRange:[[-1,5],[1,5]],mask:coreI,complement:coreJ,pivots:[6,7],pairBoundNumerator:corePairBound,pairBoundDenominator:100000000},
 faces,Wnew,
 allChecksPassed:true,
 interpretation:"Conditional exact certificate for the specified complete degree cell. Mathematical bridging and Lean verification still required; not a proof of the full H1 target."
};
return JSON.parse(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v));