'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
function circle(x){let [n,d]=x,states=new Map(),bits=[];while(!states.has(n)){states.set(n,bits.length);let c=n&1n;bits.push(Number(c));n=(n-c*d)/2n;}let p=states.get(n),pre=bits.slice(0,p),body=bits.slice(p);return {pre,body,ones:body.reduce((a,b)=>a+b,0),len:body.length};}
function Sigma(x){const {pre,body}=circle(x),poly=a=>a.reduceRight((x,b)=>4n*x+BigInt(b),0n);return add(Q(poly(pre)),Q(4n**BigInt(pre.length)*poly(body),1n-4n**BigInt(body.length)));}
function F(x){return add(add(mul(Q(-3n),mul(x,x)),mul(Q(-6n),Sigma(x))),Sigma(mul(Q(3n),x)));}
function inv(a,t){let z=1n;for(let l=1;l<t;l*=2)z=BigInt.asUintN(Math.min(t,2*l),z*(2n-a*z));return z;}
function power(x,t){return BigInt.asUintN(t,x[0]*inv(x[1],t));}
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}

const pos=(a,d)=>((a%d)+d)%d,minus=(a,b)=>add(a,Q(-b[0],b[1])),shift=(a,j)=>mul(a,Q(2n**BigInt(j)));
function tail(q,j){return Q(q[0]-q[1]*power(q,j),q[1]*(2n**BigInt(j)));}
function testRows(protectedOnly){let badPhases=0,tests=0,cuts=0,phases=0,originalRaw=0,damage=0,sumResidues=0; let seed=3917623;const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 for(let r=3;r<=11;r++){let X=2n**BigInt(r)-1n,B=X*(X+2n),prime=null,E=0;
 for(let p=3n;p<=X;p+=2n)if(X%p===0n){let n=X,e=0;while(n%p===0n){n/=p;e++;}if(p>3n||e>1){prime=p;E=e;break;}}if(!prime)continue;
 for(let a0=1n;a0<X;a0+=2n){if(a0%prime===0n)continue;let choices=[];for(let b=a0%prime;b<X;b+=prime)choices.push(b);if(!protectedOnly){choices=[];for(let g=1n;g<X;g++)if(3n*g%X)choices.push(g);}if(choices.length<2||3n*a0%X===0n)continue;
 for(let rep=0;rep<2;rep++){let m=33+random()%45,s=2+random()%6,starts=new Set([0]);while(starts.size<s)starts.add(1+random()%(m-2));starts=[...starts].sort((a,b)=>a-b);let motifs=[a0,...starts.slice(1).map(_=>choices[random()%choices.length])],qs=motifs.map(a=>Q(-a,X)),ts=motifs.map(a=>Q(-pos(3n*a,X),X));
 let qAtoms=[{b:0,q:qs[0]}],fAtoms=[],H=qs[0],sig0=Sigma(qs[0]),sig3=Sigma(ts[0]);
 for(let j=1;j<s;j++){let b=starts[j],dq=minus(tail(qs[j],b),tail(qs[j-1],b)),ds=minus(Sigma(tail(qs[j],b)),Sigma(tail(qs[j-1],b))),dy=minus(Sigma(tail(ts[j],b)),Sigma(tail(ts[j-1],b)));
  if(protectedOnly&&(dq[0]*X/dq[1])%prime)throw Error('alignment');qAtoms.push({b,q:dq});H=add(H,shift(dq,b));sig0=add(sig0,shift(ds,2*b));sig3=add(sig3,shift(dy,2*b));fAtoms.push([2*b,mul(Q(-6n),ds)],[2*b,dy]);}
 if(minus(Sigma(H),sig0)[0])throw Error('raw spread');let trueY=mul(Q(3n),H),lim=m+r+15,yr=power(trueY,lim),cur=0;
 for(let i=0;i<lim;i++){if(cur+1<s&&i===starts[cur+1])cur++;let b=starts[cur],bit=Number((yr>>BigInt(i))&1n),desired=Number((power(ts[cur],i+1)>>BigInt(i))&1n);
 if(bit!==desired){if(i>=b+r+4)throw Error('carry escaped piece');let c=Q(BigInt(bit-desired));sig3=add(sig3,shift(c,2*i));fAtoms.push([2*i,c]);damage++;}}
 if(minus(Sigma(trueY),sig3)[0])throw Error('triple spread');for(let i=0;i<s;i++)for(let j=i;j<s;j++)if(i+j)fAtoms.push([qAtoms[i].b+qAtoms[j].b,mul(Q(i===j?-3n:-6n),mul(qAtoms[i].q,qAtoms[j].q))]);
 let base=add(mul(Q(-3n),mul(qs[0],qs[0])),add(mul(Q(-6n),Sigma(qs[0])),Sigma(ts[0]))),full=F(H),ats=[...new Set([0,...fAtoms.map(x=>x[0])])].sort((a,b)=>a-b);let val=base;
 for(let k=0;k<ats.length;k++){let a=ats[k];for(let [u,v] of fAtoms)if(u===a)val=add(val,shift(v,u));let D=val[1],J=D/gcd(D,B),goal=prime**BigInt(E-(prime===3n?1:0));let gamma=0n;for(let i=0;i<s;i++)for(let j=0;j<s;j++){let bb=qAtoms[i].b+qAtoms[j].b;if(bb<=a)gamma+=((X*qAtoms[i].q[0]/qAtoms[i].q[1])*(X*qAtoms[j].q[0]/qAtoms[j].q[1]))<<BigInt(bb);}if(J!==X/gcd(X,3n*gamma))throw Error('exact quadratic signature');if(J===1n)badPhases++;if((protectedOnly&&J%goal)||J>X||(B*B)%D||D>B*X)throw Error('protected lift');let next=k+1<ats.length?ats[k+1]:3*lim; if(power(full,next)!==power(val,next))throw Error('partial-word');phases++;}
 if(minus(full,val)[0])throw Error('full F');let x=power(H,m);if(power(F(Q(x)),m)!==power(full,m))throw Error('finite input');
 let bmask=0n;for(let i=0,j=0;i<m;i++){if(j+1<s&&i===starts[j+1])j++;if(((motifs[j]>>BigInt(i%r))&1n))bmask+=2n**BigInt(i);}if(bmask!==x)throw Error('raw motif input');tests++;cuts+=s-1;originalRaw++;}
 }}return {badPhases,periodRange:[3,11],piecewiseOriginals:tests,arbitraryCuts:cuts,partialPhaseLifts:phases,localizedTripleCorrections:damage,literalFiniteInputs:originalRaw};}
function run(){let protectedMask=testRows(true),unprotectedMask=testRows(false);if(protectedMask.badPhases!==0||!unprotectedMask.badPhases)throw Error('bad-interval coverage');return{protectedMask,unprotectedMask};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
