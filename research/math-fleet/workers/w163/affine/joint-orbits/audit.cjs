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

Object.assign(C,{jointFamilies:0,commutators:0,windowChecks:0,localMoves:0,parityPairs:0,jointPairs:0,jointPolynomials:0,strictJoint:0,positiveNonzero:0,noncommutingNonzero:0,selectorSeparation:0});
const grid=b=>b.reduce((xs,m)=>xs.flatMap(x=>Array.from({length:m+1},(_,i)=>x.concat(i))),[[]]);
const key=x=>x.join(",");
const plus=(a,i,d=1)=>a.map((v,j)=>v+(i===j?d:0));
function joint(P,dirs,n,m){
 const s=dirs.length,M=symp(n),N=1<<s,A=Array.from({length:N},(_,x)=>dirs.reduce((a,E,i)=>x&(1<<i)?add(a,E):a,P)),F=A.map(defect);
 const mu=F.reduce((a,f)=>a+rank(f),0)/N;
 ok(A.every(a=>alternating(mul(M,a))),"alternating family");
 const box=grid(m.map(v=>2*v)),small=grid(m).map(a=>a.map(v=>2*v)),d=small.length;
 const powers=dirs.map((E,i)=>{let X=[I(n)];for(let j=1;j<=2*m[i];j++)X.push(mul(X[j-1],E));return X});
 const mon=new Map(box.map(a=>[key(a),a.reduce((B,v,i)=>mul(B,powers[i][v]),I(n))]));
 const rs=dirs.map((E,i)=>F.map((f,x)=>add(f,F[x^(1<<i)])));
 const us=rs.map(R=>commonIso(R.map(r=>mul(M,r)),n));
 const dual=us.map(U=>kernel(trans(U,n)));
 const comm=[];
 for(let i=0;i<s;i++)for(let j=i+1;j<s;j++){
 let D=add(mul(dirs[i],dirs[j]),mul(dirs[j],dirs[i]));
 for(let x=0;x<N;x++)ok(eq(D,add(F[x],F[x^(1<<i)],F[x^(1<<j)],F[x^(1<<i)^(1<<j)])),"polarization");
 ok(rank(D)<=4*mu,"commutator rank");comm.push(D);C.commutators++;
 }
 let W=I(n);
 function impose(f){W=kernel(W.map(f)).map(v=>mv(W,v))}
 for(let B of mon.values()){
 for(let D of comm)impose(v=>mv(D,mv(B,v)));
 for(let K of dual)impose(v=>K.reduce((x,u,i)=>x|(dot(u,mv(B,v))<<i),0));
 }
 const c=n-W.length;
 const exact=box.length*(comm.reduce((v,D)=>v+rank(D),0)+us.reduce((v,U)=>v+n-U.length,0));
 ok(c<=exact&&exact<=4*mu*box.length*(s+s*(s-1)/2),"window codim");
 C.windowChecks++;C.jointFamilies++;
 if(mu>0&&W.length>0)C.positiveNonzero++;
 if(comm.some(D=>rank(D)>0)&&W.length>0)C.noncommutingNonzero++;
 const images=small.map(a=>mon.get(key(a)));
 let min=n;
 for(let p=1;p<(1<<d);p++){
 let Q=zero(n);for(let j=0;j<d;j++)if(p&(1<<j))Q=add(Q,images[j]);
 min=Math.min(min,rank(Q));C.jointPolynomials++;
 }
 let strict=min>=c+d,found=false;
 if(strict)C.strictJoint++;
 function test(v){
 const w=new Map(box.map(a=>[key(a),mv(mon.get(key(a)),v)]));
 for(let a of box)for(let i=0;i<s;i++)if(a[i]<2*m[i]){
 ok(mv(dirs[i],w.get(key(a)))===w.get(key(plus(a,i))),"local canonical move");C.localMoves++;
 }
 for(let a of box)for(let b of box){
 let odd=a.reduce((z,x,i)=>z+((x+b[i])&1),0);
 if(odd<=1){ok(dot(w.get(key(a)),mv(M,w.get(key(b))))===0,"parity center");C.parityPairs++}
 }
 const orbit=images.map(B=>mv(B,v));
 for(let B of [M,...A.map(a=>mul(M,a))]){
 ok(rank(restr(B,orbit))===0,"joint isotropy");C.jointPairs+=d*d;
 }
 if(rank(orbit)===d)found=true;
 }
 let samples=Math.min(1<<W.length,24);
 for(let i=0;i<samples;i++)test(mv(W,i));
 if(W.length>0){test(mv(W,(1<<W.length)-1));for(let i=0;i<8;i++)test(mv(W,rnd()&((1<<W.length)-1)))}
 if(strict&&!found){for(let i=samples;i<(1<<W.length)&&!found;i++)test(mv(W,i))}
 ok(!strict||found,"joint rank union bound");
 return {mu,c,d,found,min};
}
for(let i=0;i<80;i++){
 let n=4+2*(rnd()%4),M=symp(n),s=2+rnd()%2;
 joint(mul(M,randomAlt(n)),Array.from({length:s},()=>mul(M,randomAlt(n))),n,Array(s).fill(1));
}
for(let s=2;s<=3;s++)for(let rep=1;rep<=Math.floor(15/(1<<s));rep++){
 const q=(1<<s)*rep,n=2*q,M=symp(n);
 const dirs=Array.from({length:s},(_,i)=>I(n).map((v,j)=>((Math.floor((j%q)/rep)>>i)&1)?v:0));
 const res=joint(zero(n),dirs,n,Array(s).fill(1));
 ok(res.mu===0&&res.c===0&&res.found,"joint selector orbit");
 ok(dirs.every(E=>rank(defect(E))===0),"single degree 2");
 C.selectorSeparation++;
 if(s===2&&rep>=2)ok(res.min>=res.d,"strict selector separation");
 // perturb only the first two hyperbolic coordinate pairs, leaving other blocks exact
 const mask=3|(3<<q);
 for(let j=0;j<8;j++){
 const A=()=>{let u=rnd()&mask,v=rnd()&mask;return mul(M,I(n).map(e=>(dot(u,e)?v:0)^(dot(v,e)?u:0)))};
 joint(A(),dirs.map(E=>add(E,A())),n,Array(s).fill(1));
 }
}
for(let i=0;i<15;i++){
 const n=12,M=symp(n),s=2,mask=3|(3<<6);
 const A=()=>{let u=rnd()&mask,v=rnd()&mask;return mul(M,I(n).map(e=>(dot(u,e)?v:0)^(dot(v,e)?u:0)))};
 joint(A(),[A(),A()],n,[1,2]);
}
ok(C.strictJoint>0&&C.positiveNonzero>0&&C.noncommutingNonzero>0,"nontrivial regimes");
return C;
}
console.log(JSON.stringify(audit()));
