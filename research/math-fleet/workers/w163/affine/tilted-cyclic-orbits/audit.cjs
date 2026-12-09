"use strict";
function audit(){
let seed=0x1632026; const rnd=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
const ok=(b,m)=>{if(!b)throw Error(m)};
const I=n=>Array.from({length:n},(_,i)=>1<<i);
const zero=n=>Array(n).fill(0);
const add=(...A)=>A[0].map((_,i)=>A.reduce((s,a)=>s^a[i],0));
const mv=(A,v)=>{let s=0;for(let i=0;v;i++,v>>>=1)if(v&1)s^=A[i];return s};
const mul=(A,B)=>B.map(v=>mv(A,v));
const dot=(a,b)=>{let v=a&b,s=0;while(v){s^=1;v&=v-1}return s};
const trans=(A,n)=>I(n).map(e=>A.reduce((v,a,j)=>v|(dot(e,a)<<j),0));
const kernel=A=>{let piv=new Map(),K=[];for(let i=0;i<A.length;i++){let x=A[i],y=1<<i;while(x){let k=31-Math.clz32(x);if(!piv.has(k)){piv.set(k,[x,y]);break}const [u,v]=piv.get(k);x^=u;y^=v}if(!x)K.push(y)}return K};
const rank=A=>A.length-kernel(A).length;
const eq=(A,B)=>A.every((x,i)=>x===B[i]);
const restr=(B,U)=>U.map(v=>U.reduce((s,u,i)=>s|(dot(u,mv(B,v))<<i),0));
const alternating=B=>B.every((v,i)=>!(v&(1<<i)))&&eq(B,trans(B,B.length));
const symp=n=>I(n).map((_,i)=>1<<((i+n/2)%n));
const defect=A=>add(mul(A,A),A);
const randomAlt=n=>{let B=zero(n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd()&1){B[i]^=1<<j;B[j]^=1<<i}return B};
const lowAlt=n=>{let u=rnd()&((1<<n)-1),v=rnd()&((1<<n)-1);return I(n).map(e=>(dot(u,e)?v:0)^(dot(v,e)?u:0))};
function iso(B,U){
 let S=[],W=U.slice();
 while(W.length){let i=-1,j=-1;
 for(let a=0;a<W.length&&i<0;a++)for(let b=a+1;b<W.length;b++)if(dot(W[a],mv(B,W[b]))){i=a;j=b;break}
 if(i<0)return S.concat(W);
 let a=W[i],b=W[j];S.push(a);
 W=W.filter((_,k)=>k!==i&&k!==j).map(w=>w^(dot(w,mv(B,b))?a:0)^(dot(w,mv(B,a))?b:0));
 }return S;
}
const C={families:0,directions:0,derivative:0,rankDrop:0,compression:0,orbitWindows:0,orbitVectors:0,orbitPairChecks:0,polynomials:0,strictSpectral:0,positiveMeanSpectral:0,tiltedExamples:0,polynomialCommutators:0,kernelLeakage:0,quotientChecks:0,compressedDefects:0};
function commonIso(F,n){
 let U=I(n);
 while(true){
 let G=F.map(B=>restr(B,U)),D=G.find(B=>!eq(B,G[0]));
 if(!D){let K=iso(F[0],U);ok(F.every(B=>rank(restr(B,K))===0),"common iso");return K}
 D=add(D,G[0]);let r=rank(D),K=kernel(D),next=K.map(v=>mv(U,v));
 for(let B of G){let d=rank(restr(B,K));ok(rank(B)+rank(add(B,D))>=2*d+r,"rank drop");C.rankDrop++}
 U=next;
 }
}
function family(P,dirs,n,dmax,allDirs=true){
 const M=symp(n),N=1<<dirs.length,A=Array.from({length:N},(_,x)=>dirs.reduce((a,E,i)=>x&(1<<i)?add(a,E):a,P)),F=A.map(defect);
 ok(A.every(a=>alternating(mul(M,a))),"A alternating");
 let mu=F.reduce((s,f)=>s+rank(f),0)/N;C.families++;
 for(let h=1;h<N;h++){
 if(!allDirs&&(h&(h-1)))continue;
 let E=add(A[0],A[h]),T=mul(E,E),R=F.map((f,x)=>add(f,F[x^h]));
 C.directions++;
 for(let x=0;x<N;x++){
 ok(eq(R[x],add(mul(A[x],E),mul(E,A[x]),defect(E))),"derivative");
 ok(alternating(mul(M,R[x])),"R alternating");
 for(let y=0;y<N;y++)ok(eq(add(R[x],R[y],R[0]),R[x^y]),"R affine");
 C.derivative++;
 }
 let U=commonIso(R.map(r=>mul(M,r)),n);
 let beta=R.reduce((s,r)=>s+rank(r),0)/N;
 ok(n-U.length<=2*beta&&beta<=2*mu,"compression budget");C.compression++;
 let dual=kernel(trans(U,n));
 for(let d=1;d<=dmax;d++){
 let W=I(n),power=I(n);
 for(let a=0;a<=2*d-2;a++){
 let constraints=W.map(v=>dual.reduce((s,u,i)=>s|(dot(u,mv(power,v))<<i),0));
 W=kernel(constraints).map(v=>mv(W,v));power=mul(E,power);
 }
 let c=n-W.length;ok(c<=4*mu*(2*d-1),"window budget");C.orbitWindows++;
 let powers=[I(n)];for(let i=1;i<d;i++)powers.push(mul(T,powers[i-1]));
 let min=n;for(let p=1;p<(1<<d);p++){
 let Q=zero(n);for(let j=0;j<d;j++)if(p&(1<<j))Q=add(Q,powers[j]);
 const rQ=rank(Q),l=31-Math.clz32(p);min=Math.min(min,rQ);C.polynomials++;
 const K=kernel(Q);
 for(let a of A){
  const commT=add(mul(a,T),mul(T,a)),commQ=add(mul(a,Q),mul(Q,a));
  ok(rank(commQ)<=l*rank(commT),"Horner commutator");
  const leakage=rank(K.map(v=>mv(Q,mv(a,v))));
  ok(leakage<=rank(commQ),"kernel leakage");
  C.polynomialCommutators++;C.kernelLeakage++;
 }
 if(d===dmax&&K.length>0&&rQ<n){
  let Z=[],W=K.slice();
  while(W.length){
   let i=-1,j=-1;
   for(let a=0;a<W.length&&i<0;a++)for(let b=a+1;b<W.length;b++)if(dot(W[a],mv(M,W[b]))){i=a;j=b;break}
   if(i<0)break;
   let a=W[i],b=W[j];Z.push(a,b);
   W=W.filter((_,k)=>k!==i&&k!==j).map(w=>w^(dot(w,mv(M,b))?a:0)^(dot(w,mv(M,a))?b:0));
  }
  const rad=W.length,k=Z.length,Ms=I(k).map((_,i)=>1<<(i^1)),Eprime=mul(Ms,restr(mul(M,E),Z)),Tprime=mul(Eprime,Eprime);
  ok(rad<=rQ&&n-k===rQ+rad,"quotient codim");
  let Qprime=zero(k),power=I(k);
  for(let j=0;j<d;j++){if(p&(1<<j))Qprime=add(Qprime,power);power=mul(Tprime,power)}
  ok(rank(Qprime)===0,"quotient annihilator");
  for(let a of A){
    const leakage=rank(K.map(v=>mv(Q,mv(a,v))));
    const aprime=mul(Ms,restr(mul(M,a),Z));
    ok(rank(defect(aprime))<=rank(defect(a))+Math.min(n-k,rad+leakage),"refined compression defect");
    C.compressedDefects++;
  }
  C.quotientChecks++;
 }
}
 let strict=min>=c+d,found=false;
 if(strict){C.strictSpectral++;if(mu>0)C.positiveMeanSpectral++}
 let samples=Math.min(1<<W.length,64);
 function test(v){
 let orbit=powers.map(P=>mv(P,v)),r=rank(orbit);
 for(let B of [M,...A.map(a=>mul(M,a))]){let G=restr(B,orbit);ok(rank(G)===0,"orbit not isotropic");C.orbitPairChecks+=d*d}
 C.orbitVectors++;if(r===d)found=true;
 }
 for(let i=0;i<samples;i++)test(mv(W,i));
 if(strict&&!found){for(let i=samples;i<(1<<W.length)&&!found;i++)test(mv(W,i))}
 ok(!strict||found,"rank polynomial union bound");
 }
 }
}
for(let trial=0;trial<150;trial++){
 let n=4+2*(rnd()%4),M=symp(n),s=1+rnd()%3;
 let P=mul(M,randomAlt(n)),dirs=Array.from({length:s},()=>mul(M,randomAlt(n)));
 family(P,dirs,n,Math.min(4,n/2));
}
function tilted(m,repeat){
 const irr={2:7,3:11,4:19,5:37,6:67,7:131};
 let L=I(m).map(v=>((v<<1)&((1<<m)-1))^((v&(1<<(m-1)))?(irr[m]^(1<<m)):0));
 let C0=add(mul(L,L),L),q=2*m, E=I(q).map((_,i)=>i<m?L[i]:(1<<(i-m))^(L[i-m]<<m));
 let P=I(q).map((_,i)=>i<m?C0[i]<<m:1<<i);
 let W=q*repeat;const block=A=>Array.from({length:W},(_,i)=>A[i%q]<<(q*Math.floor(i/q)));
 let lift=A=>A.concat(trans(A,W).map(v=>v<<W));
 E=lift(block(E));P=lift(block(P));
 ok(rank(defect(P))===0&&rank(defect(add(P,E)))===0,"exact tilted");
 ok(rank(defect(E))===2*W,"large direction defect");
 return [P,E,2*W];
}
for(let m=2;m<=7;m++){
 let [P,E,n]=tilted(m,1);C.tiltedExamples++;family(P,[E],n,Math.min(m+1,6));
}
for(let trial=0;trial<60;trial++){
 let m=3+(rnd()%4),[P,E,n]=tilted(m,1),M=symp(n);
 if(trial%3===0)P=add(P,mul(M,lowAlt(n)));
 else if(trial%3===1)E=add(E,mul(M,lowAlt(n)));
 else P=add(P,mul(M,lowAlt(n)),mul(M,lowAlt(n)));
 family(P,[E],n,Math.min(4,m));
}
ok(C.positiveMeanSpectral>0,"missing positive mean spectral cases");
return C;
}
console.log(JSON.stringify(audit()));
