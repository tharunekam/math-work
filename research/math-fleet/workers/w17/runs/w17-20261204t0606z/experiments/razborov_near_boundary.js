// Exact scalar and finite-hypothesis replay for the near-2/5 Razborov R0 subcase.
const edges=[[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[6,13],[7,10],[7,13],[8,9],[8,13],[8,14],[9,10],[9,15],[10,11],[10,14],[11,12],[11,15],[12,13],[12,14],[13,15],[14,15]],V=Array.from({length:16},(_,i)=>i),den=20n;
const w=[0,2,0,0,2,0,2,0,2,3,3,2,2,2,0,0].map(BigInt),I=2416;
const has=(m,i)=>Boolean((m>>i)&1),mass=m=>V.reduce((s,i)=>s+(has(m,i)?w[i]:0n),0n);
const adj=(i,j)=>edges.some(([x,y])=>(x===i&&y===j)||(x===j&&y===i));
const independent=m=>!edges.some(([i,j])=>has(m,i)&&has(m,j));
const Q=s=>2n*edges.reduce((a,[i,j])=>a+s[i]*s[j],0n);
const fail=m=>{throw Error(m);};
const degI=V.map(i=>V.reduce((s,j)=>s+(has(I,j)&&adj(i,j)?w[j]:0n),0n));
let R0=0,R1=0;
for(const i of V)if(!has(I,i)){if(2n*degI[i]<=mass(I))R0|=1<<i;else R1|=1<<i;}
let alpha=0n,beta=0n,otherMax=0n,countMax=0;
for(let m=0;m<65536;m++)if(independent(m)){
 const a=mass(m);if(a>alpha)alpha=a;
 if((m&~R0)===0&&a>beta)beta=a;
 const maximal=V.every(i=>has(m,i)||!independent(m|(1<<i)));
 if(maximal){countMax++;if(m!==I&&a>otherMax)otherMax=a;}
}
const l=V.map(i=>has(5392,i)?w[i]:i===6?1n:0n),comp=V.map(i=>w[i]-l[i]);
if(alpha!==8n||mass(I)!==8n||otherMax!==7n||beta!==5n||mass(R0)!==10n||mass(R1)!==2n)fail("boundary subset data");
if(V.some(i=>!has(I,i)&&w[i]>0n&&degI[i]<4n))fail("a cheaper outside class exists");
if(l.reduce((a,b)=>a+b,0n)!==10n||Q(l)!==14n||Q(comp)!==16n)fail("alternate mask fails");
if(3n*115n**2n>=40000n)fail("lambda cutoff");
if(8069n*650n>=5700000n)fail("d0 lower and upper must conflict");
const frac=(n,d)=>[n.toString(),d.toString()];
const output={alphaInterval:[frac(39999n,100000n),frac(2n,5n)],betaLessRBranch:"impossible for both mixtures to have energy >1/25",lambdaUpper:frac(1n,115n),d0Upper:frac(8069n,5700000n),d0Lower:frac(1n,650n),counterexample:{den:20,weights:w.map(Number),uniqueMaximumMaximalIndependentMask:I,otherMaximalNumerator:Number(otherMax),R0,R1,betaNumerator:Number(beta),minOutsidePositivePrice:4,sparseOther:{mask:5392,pivot:6,residualNumerator:1,Q:frac(Q(l),den*den),Qcomp:frac(Q(comp),den*den)}},status:"Exact arithmetic and strategy test only; full H1 remains open."};
return output;