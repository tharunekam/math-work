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

function smallResiduals(maxR=32){
 const hex=Array.from({length:16},(_,i)=>({n:pc(BigInt(i)),s:[0,1,2,3].reduce((z,j)=>z+((i>>j)&1)*(4**j),0).toString(16).padStart(2,'0')}));
 const pop=n=>{let s=0;for(let c of n.toString(16))s+=hex[parseInt(c,16)].n;return s;};
 const spr=n=>BigInt('0x'+Array.from(n.toString(16),c=>hex[parseInt(c,16)].s).join(''));
 const cg=(a,b)=>b?cg(b,a%b):a;const result=[];
 for(let r=1;r<=maxR;r++){const X=(1n<<BigInt(r))-1n,period=126*r,rep=(1n<<BigInt(period))-1n,B=rep*(rep+2n),N=147n*X*X,g0=N/gcd(N,B),gg=Number(g0),xi=Number(X);
 let low=0,min=[1n,0n],arg=0,below=[],denZero=0;
 const residues=new Set();
 function squareDivisor(k){let n=k,d=1n;for(let p=3n;p*p<=n;p+=2n){let e=0;while(n%p===0n){n/=p;e++;}if(e)d*=p**BigInt(Math.ceil(e/2));}if(n>1n)d*=n;return d;}
 for(const z of [1n,3n])if(g0%z===0n){const step=squareDivisor(g0/z);for(let v=step;v<=X;v+=2n*step)residues.add(v.toString());}
 for(let aa of residues){const ab=BigInt(aa),A=Number(ab),g=Number(g0/gcd(g0,ab*ab));if(g>3)throw Error('sieve');low++;
 let a=BigInt(A),q=Q(a,21n*X),trip=Q(3n*a,21n*X);
 function linear(z){const tail=(z[1]-z[0])/2n,word=tail*rep/z[1];if(tail*rep%z[1])throw Error('period');return[pop(word),add(Q(1n),Q(-4n*spr(word),B))];}
 const [xx,sq]=linear(q),[yy,sy]=linear(trip),f=add(add(mul(Q(-3n),mul(q,q)),mul(Q(-6n),sq)),sy);if(f[1]/gcd(B,f[1])!==BigInt(g))throw Error('denominator');
 if(f[1]===1n){denZero++;below.push(A);continue;}
 let Z=252*r*g,M=(1n<<BigInt(Z))-1n;if(M%f[1])throw Error('third period');let n=f[0],d=f[1],prec=(n<0n?-n:n).toString(2).length+1,word=power(f,prec),state=(n-d*word)/(1n<<BigInt(prec)),fc=pop((-state)*(M/d));
 let denom=BigInt(Z*r),rho=BigInt(fc)*denom/BigInt(Z),diff=BigInt(yy-xx)*denom/BigInt(period),theta=BigInt(pop(a))*denom/BigInt(r),mm=(x)=>x<0n?x:0n;
 let z=Q(2n*theta+3n*(2n*rho+diff+theta)+mm(2n*rho+diff+theta)+mm(rho+diff+theta),2n*denom);if(!min[1]||z[0]*min[1]<min[0]*z[1]){min=z;arg=A;}if(16n*z[0]<11n*z[1])below.push(A);
 }result.push({r,g0:gg,low,below,integer:denZero,minimum:min.join('/'),arg});}
 return result;
}
function run(){
 const P=[0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,5,4,4,3,2,0,0];
 const C=t=>Math.max(0,Math.floor((t-1)/7));
 let edges=0;for(let t=0;t<=21;t++)for(let w=0;w<2;w++){
  const x=(t+w)%2,y=(3*x+C(t))%2,tt=(21*x+w+t)/2;if(C(tt)!==Math.floor((3*x+C(t))/2)||6*(x-y)>2+w+P[tt]-P[t])throw Error('potential');edges++;}
 const fixed=smallResiduals(32);if(fixed.some(r=>{let [n,d]=r.minimum.split('/').map(BigInt);return r.below.length||r.integer||10n*n<=19n*d;}))throw Error('small-lift escape');
 const d0=99999998n,rows=[];let global=null;
 function minrat(a,b){return a[0]*b[1]<=a[1]*b[0]?a:b;}
 for(let r=1;r<=14;r++){let X=2n**BigInt(r)-1n,Q0=21n*X,ell=r;while((2n**BigInt(ell)-1n)%Q0)ell+=r;
 let B=2n**BigInt(2*ell)-1n,n=147n*X*X,g0=n/gcd(n,B),least=null,idx=null;
 for(let G=1n;G<=g0;G+=2n){if(g0%G)continue;
 // for integral or three-element lifts here, the same mask is among the exact low-g cases at the coarser period 252r.
 let a=G<5n?Q(1n):minrat(Q(1n),add(add(Q(1n),Q(-3n,2n*G)),Q(9n,4n*BigInt(r))));
 if(a[0]*3n<=2n*a[1])throw Error('initial');
 const margin=Q((3n*a[0]-2n*a[1])*d0,6n*a[1]);
 // Spreads have archimedean size <=2; numerator bit length <2ell+r+12 for any permitted integer carry.
 const err=BigInt(2*ell)*G+BigInt(2*ell+4*(2*ell+r+12)+2*r+2400);
 const remain=add(margin,Q(-err));if(remain[0]<1000000n*remain[1])throw Error('no global reserve '+r+'/'+G);
 if(least===null||remain[0]*least[1]<least[0]*remain[1]){least=remain;idx=G;}}
 rows.push({r,ell,g0:Number(g0),worstDivisor:Number(idx),areaMarginInUnitsR:least.join('/')});
 if(global===null||least[0]*global[1]<global[0]*least[1])global=least;
 }
 const gr=[];for(let r=6;r<=12;r++){const x=2n**BigInt(r)-1n,B=2n**BigInt(252*r)-1n,n=147n*x*x,g=n/gcd(n,B);if(g<32n)throw Error('small progression');gr.push(Number(g));}
 // For d >= 2,000,000 r*2^r the coarser uniform error 19000 r*2^r fits in d/96, leaving > d/2048.
 if(1n*2000000n*2048n<=96n*(19000n*2048n+2000000n))throw Error('uniform margin');
 const bigD=2n**26n,tN=19n,tD=75n; if(5n*tN*tN+54n*tN*tD-14n*tD*tD!==5n||bigD/(12n*tD*tD)<100n)throw Error('density cutoff');
 const numMasks=(1n<<32n)-1n;
 return {potential:P,transitions:edges,smallLiftRows:fixed,totalLowLiftMasks:fixed.reduce((a,r)=>a+r.low,0),allMasksThrough32AtLargeD:numMasks.toString(),allHeightThrough14:rows,globalRemaining:global.join('/'),pureProgressionLifts6To12:gr,uniformCutoffFactor:2000000};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
