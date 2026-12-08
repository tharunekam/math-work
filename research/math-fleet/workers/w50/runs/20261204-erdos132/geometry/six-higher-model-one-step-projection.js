'use strict';
const {cyclo,dec,bank}=require('./six-higher-eight-pin-curve-sieve.js');
const {nztrim,primitiveZ,divZ,gcdZ,prodZ,diffZ,primitiveMat,zmat,atZ,interpolate}=require('./six-higher-model-nine-projection.js');
const {modelOneSix,modelOneUnit}=require('./six-higher-model-one-reflected-spokes.js');
function gcdEvidence(inputs){const factors=new Map();const keep=f=>{f=primitiveZ(f);if(f.length>1)factors.set(f.join(),f);};
 const norm=P=>{P=P.slice();while(P.length&&!P.at(-1).length)P.pop();if(!P.length)return [];const z=primitiveMat(P);keep(z.content);return z.rows;};
 function join(P,Q){P=norm(P);Q=norm(Q);while(Q.length){while(P.length>=Q.length){const i=P.length-Q.length,A=P.at(-1),B=Q.at(-1),R=P.map(t=>prodZ(t,B));for(let j=0;j<Q.length;j++)R[i+j]=diffZ(R[i+j],prodZ(Q[j],A));P=norm(R);}[P,Q]=[Q,P];}return P;}
 let g=[];for(const m of inputs){if(g.length===1)break;g=join(g,m);}return {g,factors:[...factors.values()]};}
function wordProjection(chart,word,bank=modelOneSix(chart)){const a=bank.diff.find(t=>t.i===word[0]&&t.j===word[1]),b=bank.diff.find(t=>t.i===word[2]&&t.j===word[3]),z=bank.gen(a,b);if(z.generic)return {anchor:true};
 const M=[z.first,z.second].map(f=>zmat(f)),e=gcdEvidence(M);if(e.g.length===1)return {factors:e.factors};
 const J=zmat(modelOneUnit(chart,a,b)),factors=new Map();const add=p=>{if(p.length>1)factors.set(p.join(),p);};e.factors.forEach(add);
 for(const q of bank.diff){const h=gcdEvidence([e.g,...bank.extra(a,b,q).map(t=>zmat(t))]);h.factors.forEach(add);if(h.g.length>1){let K=[[1n]];for(let i=1;i<h.g.length;i++){const p=Array.from({length:K.length+J.length-1},()=>[]);for(let k=0;k<K.length;k++)for(let j=0;j<J.length;j++)p[k+j]=diffZ(p[k+j],prodZ(K[k],J[j]).map(t=>-t));K=p;}
 const t=gcdEvidence([h.g,K]);t.factors.forEach(add);if(t.g.length!==h.g.length)throw Error('uncontrolled nonunit branch');
 // To transport divisibility to a special U one must also retain the lead of h.g and every denominator in exact V pseudo-division.
 let Q=K;while(Q.length>=h.g.length){const d=Q.length-h.g.length,A=Q.at(-1),B=h.g.at(-1),R=Q.map(p=>prodZ(p,B));for(let j=0;j<h.g.length;j++)R[d+j]=diffZ(R[d+j],prodZ(h.g[j],A));while(R.length&&!R.at(-1).length)R.pop();Q=R;}if(Q.length)throw Error('failed direct radical containment');add(h.g.at(-1));}}
 return {factors:[...factors.values()]};}
function sylvesterZ(f,g){const m=f.length-1,n=g.length-1;if(m<0||n<0)return 0n;if(!m)return f[0]**BigInt(n);if(!n)return g[0]**BigInt(m);
 const M=Array.from({length:m+n},()=>Array(m+n).fill(0n));for(let j=0;j<n;j++)for(let k=0;k<=m;k++)M[j][j+k]=f[m-k];for(let j=0;j<m;j++)for(let k=0;k<=n;k++)M[n+j][j+k]=g[n-k];
 let den=1n,sign=1n;for(let i=0;i+1<M.length;i++){if(!M[i][i]){const j=M.findIndex((q,k)=>k>i&&q[i]);if(j<0)return 0n;[M[i],M[j]]=[M[j],M[i]];sign=-sign;}
 const L=M[i][i];for(let j=i+1;j<M.length;j++)for(let k=i+1;k<M.length;k++){const x=L*M[j][k]-M[j][i]*M[i][k];if(x%den)throw Error('Bareiss exact division failed');M[j][k]=x/den;}den=L;}return sign*M.at(-1).at(-1);}
function allResZ(A,B){if(!A.length||!B.length)return [];const dx=P=>Math.max(...P.map(p=>p.length-1)),D=(A.length-1)*dx(B)+(B.length-1)*dx(A),s=3,arr=Array.from({length:D+1},(_,i)=>{const x=BigInt(s+i);return sylvesterZ(A.map(p=>atZ(p,x)),B.map(p=>atZ(p,x)));});return interpolate(arr,s);}
function physicalCosine(P,forbiddenOrders=[1,2,3,4,5]){if(P.length<=1)return [];P=primitiveZ(P);const der=P.slice(1).map((v,i)=>v*BigInt(i+1));P=divZ(P,gcdZ(P,der));P=gcdZ(P,P.slice().reverse());for(const d of forbiddenOrders){const z=divZ(P,cyclo(d).map(BigInt));if(z!==null)P=z;}if(P.length<=1)return [];if(P.length%2!==1||P.some((x,i)=>x!==P.at(-1-i)))throw Error('reciprocal reduction');
 const m=(P.length-1)/2;let t=[P[m]],a=[2n],b=[0n,1n];for(let k=1;k<=m;k++){t=diffZ(t,b.map(x=>-x*P[m+k]));[a,b]=[b,diffZ([0n,...b],a)];}return primitiveZ(t);}
function modelOneFirstPair(chart,ii,jj){const bank=modelOneSix(chart),a=bank.diff.find(x=>x.i===ii&&x.j===jj),rows=[];for(const b of bank.diff){
 const w=[ii,jj,b.i,b.j],z=bank.gen(a,b);if(z.generic){rows.push({word:w,existingPin:true});continue;}const m=zmat(z.first),n=zmat(z.second),r=allResZ(m,n);
 const source=r.length?[r]:wordProjection(chart,w,bank).factors,curves=new Map();for(const f of source){const R=physicalCosine(f);if(R.length>1)curves.set(R.join(),R.map(String));}
 rows.push({word:w,branch:r.length?'four':'six',cosinePolynomials:[...curves.values()]});}
 return rows;}

module.exports={gcdEvidence,wordProjection,sylvesterZ,allResZ,physicalCosine,modelOneFirstPair};
if(require.main===module){const Z=require('./six-higher-torus-charts.js').torus(require('./six-circular-angular-sections.json').higherSections[1]);console.log(JSON.stringify(modelOneFirstPair(Z,Number(process.argv[2]),Number(process.argv[3]))));}
