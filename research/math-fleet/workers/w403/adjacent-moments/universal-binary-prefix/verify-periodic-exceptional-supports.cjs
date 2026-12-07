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

function unitCases(maxR=36){const res=[],hist=[];const hex=Array.from({length:16},(_,i)=>[pc(BigInt(i)),[0,1,2,3].reduce((t,j)=>t+((i>>j)&1)*4**j,0).toString(16).padStart(2,'0')]);const pop=n=>[...n.toString(16)].reduce((s,k)=>s+hex[parseInt(k,16)][0],0),sp=n=>BigInt('0x'+[...n.toString(16)].map(c=>hex[parseInt(c,16)][1]).join(''));
 function div(k){let d=1n;for(let p=3n;p*p<=k;p+=2n){let a=0;while(k%p===0n){k/=p;a++;}if(a)d*=p**BigInt((a+1)>>1);}return d*k;}
 for(let r=1;r<=maxR;r++){let X=(1n<<BigInt(r))-1n,B=X*(X+2n),step=div(X/gcd(X,3n)),br=null,arg=null,number=0,ints=0,bad=[],gi=0;for(let a=step;a<=X;a+=2n*step){number++;
 let q=Q(-a,X),tri=mul(Q(3n),q),k=r+2,yword=power(tri,k),state=(tri[0]-tri[1]*yword)/(1n<<BigInt(k)),tail=-state*X/tri[1],sy=add(Q(sp(yword)),Q(-(4n**BigInt(k))*sp(tail),B)),Fq=add(add(mul(Q(-3n),mul(q,q)),Q(6n*sp(a),B)),sy);
 let lift=Fq[1]/gcd(Fq[1],B);if(lift!==1n)throw Error('nonunit initial class');let third=0,integer=Fq[1]===1n;if(integer){ints++;third=Fq[0]+2n<0n?2*r:0;}else{let t=(Fq[0]<0n?-Fq[0]:Fq[0]).toString(2).length+1,z=power(Fq,t),tail=(Fq[0]-Fq[1]*z)/(2n**BigInt(t));third=pop(-tail*B/Fq[1]);}
 const delta=2*(pop(tail)-pop(a));let numer=2*third+delta+Math.min(0,third+delta),C=Q(BigInt(numer),BigInt(2*r));
 if(br===null||C[0]*br[1]<br[0]*C[1]){br=C;arg=a.toString();}if(C[0]<=0n)bad.push([a.toString(),C.join('/')]);}
 res.push({r,number,integers:ints,minimum:br.join('/'),arg,bad});}return res;}
function run(){let units=unitCases(36);if(units.some(x=>x.bad.length||x.integers||(()=>{let [n,d]=x.minimum.split('/').map(BigInt);return 20n*n<13n*d;})()))throw Error('small denominator');
 const N=100000002n,bounds=[];let min=null,mino;
 const slope=(v,w)=>Q(v,w),sub=(v,k)=>add(v,Q(-k));function bin(n,k){let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n+1-i)/BigInt(i);return b;}
 for(let r=1;r<=25;r++){const rr=BigInt(r),X=(1n<<rr)-1n,Jmax=X/gcd(X,3n);
 const one=sub(Q(13n*N,20n),27n*rr+40n),small=sub(Q(N,rr+5n),200n*rr*rr+25n*rr+40n);
 let large,j=null;
 if(r<=22){large=sub(Q(197n*(N-rr),200n),2n*rr*Jmax+25n*rr+40n);}
 else {j=[11,10,9][r-23];let Br=0n;for(let i=0;i<j;i++)Br+=BigInt(j-i)*bin(r,i);
  large=sub(Q(2n*BigInt(3*j-r+1)*(N-rr),rr+1n),6n*Br+14n*rr+16n);}
 let values=[one,small,large],lo=values.reduce((a,b)=>a[0]*b[1]<b[0]*a[1]?a:b);if(lo[0]<=1000000n*lo[1])throw Error('cutoff');
 if(!min||lo[0]*min[1]<min[0]*lo[1]){min=lo;mino=r;}bounds.push({r,Jmax:Jmax.toString(),thresholdNumerator:j,guaranteedAreaMargin:lo.join('/')});}
 let orbitCases=0,blocks=0,rawCounts=0;
 for(let r=2;r<=9;r++){let X=(1n<<BigInt(r))-1n,B=X*(X+2n),mask=X,blockMod=1n<<(2n*BigInt(r));
 for(let a=1n;a<=X;a+=2n){let x=Q(-a,X),f=F(x),D=f[1],J=X/gcd(X,3n*a*a);if(D/gcd(D,B)!==J)throw Error('lift');if(J<3n)continue;
  let L=5*r+8,p=power(f,L),state=(f[0]-D*p)/(1n<<BigInt(L)),init=state,I=inv(D,2*r),xs=new Set(),ys=new Set(),ones=0;
  for(let t=0n;t<J;t++){const w=BigInt.asUintN(2*r,state*I);xs.add((w&mask).toString());ys.add((w>>BigInt(r)).toString());ones+=pc(w);state=(state-D*w)/blockMod;}
  if(state!==init||BigInt(xs.size)!==J||BigInt(ys.size)!==J||BigInt(ones)<BigInt(r)*(J-1n))throw Error('orbit');orbitCases++;blocks+=Number(J);
  for(let k=1;k<=3;k++){const M=1n<<BigInt(k*r),finite=a*(M-1n)/X;if(power(F(Q(finite)),k*r)!==power(f,k*r))throw Error('literal');rawCounts++;}}}
 return {unitLiftRows:units,unitLiftMasks:units.reduce((a,z)=>a+z.number,0),worstUnitCredit:'13/20',allHeightRows:bounds,minimumPopulation:N.toString(),minimumFiniteMargin:min.join('/'),attainingBoundRow:mino,independentOrbits:orbitCases,distinctBlockChecks:blocks,finiteTruncationChecks:rawCounts};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
