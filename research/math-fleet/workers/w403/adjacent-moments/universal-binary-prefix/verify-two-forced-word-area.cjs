'use strict';
const bit=(x,i)=>Number(x>>BigInt(i)&1n), pop=x=>{let s=0;while(x){x&=x-1n;s++;}return s;}, pow=(k)=>1n<<BigInt(k), mask=(n)=>pow(n)-1n, norm=(x,l)=>BigInt.asUintN(l,x),spread=(x,k)=>{let w=0n;for(let i=0;x;i++,x>>=1n)if(x&1n)w+=pow(k*i);return w;};
function events(x){const out=[];for(let i=0;i<=x.toString(2).length;i++){let d=bit(x,i)-(i?bit(x,i-1):0);if(d)out.push([i,-d]);}return out;}
function moment(d,ms,N){let e=[1n];for(let i of ms){e.push(0n);for(let j=e.length-1;j>0;j--)e[j]=norm(e[j]+(e[j-1]<<BigInt(i)),N);}let w=1n,c=1n;for(let i=1;i<e.length;i++){c=norm(c*BigInt(d+i-1),N);w=norm(w+c*e[i],N);}return w;}
function run(){let seed=104729;function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}let cases=0,atoms=0,fullWordChecks=0,phaseChecks=0,localGood=0,tripletBad=0,counts=0;const den=21n;
 for(let R=1;R<=72;R++)for(let k=0;k<18;k++){let M=pow(R),N=4*R,x=norm(BigInt(random())+(BigInt(random())<<32n)+(BigInt(random())<<64n),R)|1n,t=norm(BigInt(random())+(BigInt(random())<<32n),R),u=norm(BigInt(random())+(BigInt(random())<<32n),R);if(k%3===0){x=norm(pow(1+random()%R)-1n,R)|1n;t=norm((pow(1+random()%R)-1n)<<BigInt(random()%R),R);}if(!k)t=u=0n;
 let T=[];for(let i=0;i<R;i++){if(bit(x,i))T.push(R+i);if(bit(t,i))T.push(2*R+i);if(bit(u,i))T.push(3*R+i);}if(k%5===0)T.push(5*R+11);
 const target=moment(3,T,N),S=[],e=[1n],fact=[1n];let W=1n,sm=0n;for(let i=R;i<4*R;i++)if(bit(target-W,i)){S.push(i);sm+=pow(i);e.push(0n);fact.push(norm(fact[fact.length-1]*BigInt(fact.length),N));for(let j=e.length-1;j;j--)e[j]=norm(e[j]+(e[j-1]<<BigInt(i)),N);W=0n;for(let j=0;j<e.length;j++)W=norm(W+fact[j]*e[j],N);}
 if(W!==target)throw Error('literal inversion');let y=norm(3n*x,R),g=3n*x/M,f=g+6n*x*x-y*y-6n*spread(x,2)+spread(y,2)+3n*t;
 let Z=f+M*(x**3n-6n*g*x+6n*x*spread(x,2)+3n*x*spread(y,2)+20n*spread(x,3)-2n*spread(y,3)-6n*x*t+3n*u);
 if((sm>>BigInt(2*R))!==norm(Z,2*R)||norm(sm>>BigInt(R),R)!==y)throw Error('two raw words');fullWordChecks++;
 // Construct 21-scaled rational atoms independently, indexed by their first possible bit.
 const xx=events(x),yy=events(y),tt=events(t),uu=events(u),cells=new Map();function atom(i,w){if(i>=2*R)return;cells.set(i,(cells.get(i)||0n)+w*pow(i));atoms++;}
 atom(0,den*g);
 function one(es,shift,h,co){for(let [i,s]of es)atom(shift+h*i,co*BigInt(s));}
 function two(es1,es2,shift,st,co){for(let [i,s]of es1)for(let [j,v]of es2)atom(shift+i+st*j,co*BigInt(s*v));}
 two(xx,xx,0,1,126n);two(yy,yy,0,1,-21n);one(xx,0,2,-42n);one(yy,0,2,7n);one(tt,0,1,63n);
 for(let [i,s]of xx)for(let [j,v]of xx)for(let [l,p]of xx)atom(R+i+j+l,den*BigInt(s*v*p));
 one(xx,R,1,-126n*g);two(xx,xx,R,2,42n);two(xx,yy,R,2,21n);one(xx,R,3,60n);one(yy,R,3,-6n);two(xx,tt,R,1,-126n);one(uu,R,1,63n);
 let partial=0n;for(let i=0;i<2*R;i++){partial+=cells.get(i)||0n;
 let a=bit(y,Math.floor(i/2)),j=Math.floor((i-R)/3),b=i>=R?bit(x,j):0,c=i>=R?bit(y,j):0,expected=-7n*BigInt(a)+M*(-60n*BigInt(b)+6n*BigInt(c));
 if((partial-expected)%den!==0n)throw Error('exact local phase');phaseChecks++;
 if((partial-den*Z)%pow(i+1)!==0n)throw Error('local prefix');
 if(b===c){localGood++;let rep=Number(((-3n*partial)%63n+63n)%63n);const num=pop(BigInt(rep));if(num!==[0,2,3,4][2*a+b])throw Error('six-bit pattern');}else tripletBad++;
 }counts+=S.length;cases++;}
 return {literalFiniteTargets:cases,fullTwoWordRecoveries:fullWordChecks,literalOrdinaryMarks:counts,rationalAtomsBeforeGrouping:atoms,exactPartialWordsAndResidues:phaseChecks,goodTruthTableSites:localGood,sitesWithTripledCarryDiscrepancy:tripletBad};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
