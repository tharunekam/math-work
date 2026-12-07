'use strict';
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}



function audit(profile,first,last){
const S=10n**9n,C=10n**6n,E=1000001n,K=4096n,g=profile.values.map(BigInt),tol=10n**8n,r=tol+1n,s=tol-1n;
function check(v,m){if(!v)throw Error(m);}
function roof(a,b){return (a+b-1n)/b;}
const out=[],worst={};function max(k,a,b,n){if(!worst[k]||a*worst[k][1]>b*worst[k][0])worst[k]=[a,b,n];}
const beta=12n,den=100n*s-(100n-beta)*r;check(den>0n&&r*beta*tol*C*C<=den*s*E*E&&r*r*beta*C*C<=den*tol*E*E,'factor');
for(let n=first;n<=last;n++){
 const N=BigInt(n),a=approximate(n),denom=N*N*S*S,half=Math.floor((n-1)/2);
 let sum=0n,wt=0n,s2=0n,m2=0n,ed=0n,mn=a[0],mx=a[0],over=0n,rel=0n,rowmax=0n,errmax=0n;
 for(let i=0;i<n;i++){const z=a[i],I=BigInt(i);check(z>=S&&z===a[n-1-i],'symmetric proposal '+n);if(i<=half&&i)check(z>=a[i-1],'hull monotonicity');
 sum+=z;wt+=I*z;s2+=z*z;m2+=z*z*(2n*I+1n-N)**2n;if(z<mn)mn=z;if(z>mx)mx=z;
 const v=(i&&z>a[i-1]?z-a[i-1]:i?a[i-1]-z:0n);if(v>ed)ed=v;
 const x=K*(2n*I+1n)-N,d=2n*N;let ix=Number(x/d);ix=Math.max(0,Math.min(4094,ix));const rem=x-BigInt(ix)*d;
 const G=(d-rem)*g[ix]+rem*g[ix+1],v1=roof(z*E*C*d*10n**12n,S*C*G),v2=roof(G*S*E*10n**12n,C*d*C*z);if(v1>rel)rel=v1;if(v2>rel)rel=v2;
 }
 let prefix=0n;for(let i=0;i<n;i++){let t=a[i]*wt-denom;if(t<0n)t=-t;if(t>errmax)errmax=t;
 const e=a[i]**2n*(s2*(2n*BigInt(i)+1n-N)**2n+m2);if(e>rowmax)rowmax=e;prefix+=a[i];wt+=2n*prefix-sum;}
 check(errmax*tol<=denom,'residual');check((N*N-4n)*tol*100n>=8n*N*N*r*12n,'normalized initial overlap');
 check(mn*C*1000n>=1075n*S*E&&mx*E*100n<=256n*S*C,'natural range');
 check(a[0]*E*10n<=11n*S*C,'endpoint');check(s2*E**2n*100n<=365n*N*S*S*C**2n,'mean square');
 check(100n*N*(ed*C*C+mx*(E*E-C*C))<=414n*S*E*C,'adjacent slope');check(rowmax*E**4n*10n<=14n*4n*N**3n*S**4n*C**4n,'row square');
 check(rel<=1000100000000n,'pointwise profile at '+n);
 const hull=[];for(let i=0;i<=half;i++){const m=a[i],b=-BigInt(i)*m;if(hull.length&&m===hull[hull.length-1][0])continue;
 while(hull.length>1){const [m1,b1]=hull[hull.length-2],[m2,b2]=hull[hull.length-1];if((b1-b2)*(m-m2)<(b2-b)*(m2-m1))break;hull.pop();}hull.push([m,b]);}
 let at=0;for(let j=0;j<n;j++){const x=BigInt(j);while(at+1<hull.length&&hull[at][0]*x+hull[at][1]<=hull[at+1][0]*x+hull[at+1][1])at++;
 const val=a[j]*(hull[at][0]*x+hull[at][1]);if(val>over)over=val;}
 check(1000n*over*E**2n<=1724n*N*S**2n*C**2n,'natural entry at '+n);
 max('relativeProfile',rel,10n**12n,n);max('residual',errmax,denom,n);max('entry',over*E**2n,N*S**2n*C**2n,n);max('rowSquared',rowmax*E**4n,4n*N**3n*S**4n*C**4n,n);max('meanSquare',s2*E**2n,N*S*S*C**2n,n);max('slope',N*(ed*C*C+mx*(E*E-C*C)),S*E*C,n);
}
return {first,last,count:last-first+1,worst:Object.fromEntries(Object.entries(worst).map(([k,[a,b,n]])=>[k,{at:n,upperTrillionths:String(roof(a*10n**12n,b))}]))};
}
function uniform(profile,shapeVerify){
const Q=10n**12n,G=10n**6n,M=4096n,ys=profile.values.map(BigInt),up=(a,b)=>(a+b-1n)/b;
function check(t,m){if(!t)throw Error(m);}
check(ys.length===4096&&profile.units===1000000&&ys.every((v,i)=>v===ys[4095-i]),'profile identity');
let x=[0n,...ys.map((_,i)=>2n*BigInt(i)+1n),2n*M],y=[3n*ys[0]-ys[1],...ys.map(v=>2n*v),3n*ys.at(-1)-ys.at(-2)];
let area=0n,fm=0n,tv=0n,gap=0n,slopeMax=0n,slopeTV=0n,lastSlope=null,ap=[],fp=[];
const T=2n*M,U=2n*G,abs=x=>x<0n?-x:x;
for(let i=0;i+1<x.length;i++){const w=x[i+1]-x[i],a=w*(y[i]+y[i+1]),b=3n*x[i]*a+w*w*(y[i]+2n*y[i+1]),d=(y[i+1]-y[i])*T/w;
 check((y[i+1]-y[i])*T===d*w,'integer slope');if(abs(d)>slopeMax)slopeMax=abs(d);if(lastSlope!==null)slopeTV+=abs(d-lastSlope);lastSlope=d;tv+=abs(y[i+1]-y[i]);
 if(i<ys.length-1&&abs(ys[i]-ys[i+1])>gap)gap=abs(ys[i]-ys[i+1]);ap.push(a);fp.push(b);area+=a;fm+=b;
}
check(slopeMax<4n*U&&slopeTV<18n*U&&2n*tv<6n*U&&2n*tv*100n<589n*U,'variation');
check(y.every((v,i)=>i===0||i>x.length/2||v>=y[i-1]),'half profile monotone');
check(gap<=960n&&y.every(v=>100n*v<255n*U&&v>U),'pointwise bounds');
let pa=0n,pf=0n,err=0n,dd=6n*T*T*U*U;for(let i=0;i<x.length;i++){const v=abs(y[i]*(2n*(3n*x[i]*pa-pf)+fm-3n*x[i]*area)-dd);if(v>err)err=v;if(i<ap.length){pa+=ap[i];pf+=fp[i];}}
check(err*10n**6n<dd,'linear profile residual');const rows=[];
for(const [n,e,eps] of [[1000,1000040,10500],[3000,1000008,2300]]){
 const N=BigInt(n),E=BigInt(e),epsilon=BigInt(eps),tt=10n**9n,r=tt+epsilon,s=tt-epsilon;
 const cont=up(Q*err,dd)+up(34n*Q,8n*M*M),disc=cont+up(255n*29n*Q,100n*8n*N*N);
 check(disc<=epsilon*1000n,'raw row residual');
 const geom=shapeVerify(profile,n,0),raw=BigInt(geom.minimumRawOverlap),entry=BigInt(geom.maximumRawEntry);check(entry<=1724000000n&&E*E*999800n<=G**3n,'natural entry enclosure');check(100n*raw>=38n*r,'normalized raw overlap');
 const den=100n*s-62n*r;check(den>0n&&r*38n*tt*G*G<=den*s*E*E&&r*r*38n*G*G<=den*tt*E*E,'true scale factor');
 const maxY=y.reduce((a,b)=>a>b?a:b),minY=y.reduce((a,b)=>a<b?a:b),edge=y[0]*N+4n*U;
 check(1000n*minY*G>1075n*U*E&&100n*maxY*E<256n*U*G&&10n*edge*E<11n*N*U*G,'range and endpoint');
 // A rectangle of width 1/4096 in x; the surviving natural grid is an entire midpoint subinterval.
 let inner=0n,worstSlope=0n;for(let i=2047;i>=0;i--){inner+=2n*(ys[i]+480n);const side=(ys[i]+480n)*N+2n*G;
 const b=up(Q*E**3n*side**2n*(8n*N*N*inner+18n*M*G),G**3n*(G*N)**2n*(8n*N*N*M*G));if(b>worstSlope)worstSlope=b;}
 check(100n*worstSlope<414n*Q,'uniform adjacent increment');
 let as=0n,bs=0n;for(let i=0;i<4096;i++){const a=(ys[i]+480n)**2n,d=2n*BigInt(i)+1n-M;as+=a;bs+=a*(3n*d*d+1n);}
 // TV((g^2)')<116, TV(((x-1/2)^2 g^2)')<65.
 const A=up(Q*E*E*(8n*N*N*as+116n*M*G*G),G*G*8n*N*N*M*G*G),
 B=up(Q*E*E*(8n*N*N*bs+65n*12n*M**3n*G*G),G*G*8n*N*N*12n*M**3n*G*G);
 check(100n*A<365n*Q&&1000n*B<181n*Q,'moments');
 let row=0n;for(let i=0;i<2048;i++){const d=M-2n*BigInt(i),v=up((ys[i]+480n)**2n*E*E*(A*d*d+B*4n*M*M),G**4n*4n*M*M);if(v>row)row=v;}
 check(1000n*row<1394n*Q,'natural squared row');
 const actualOverlap=raw*G*G/(E*E);check(actualOverlap>=380000000n,'scaled natural overlap');
 rows.push({nMin:n,epsBillionths:eps,maxNaturalEntryBillionths:String(entry),uniformFactorMillionths:e,rawOverlapBillionths:String(raw),minimumTrueOverlapBillionths:String(actualOverlap),discreteResidualTrillionths:String(disc),maxAdjacentSlopeTrillionths:String(worstSlope),meanSquareTrillionths:String(A),centralMomentTrillionths:String(B),maxRowSquaredTrillionths:String(row),frobSquaredTrillionths:String(up(2n*A*B,Q)-Q)});
}return {knotResidualNumerator:String(err),knotResidualDenominator:String(dd),rows};}
function directOverlap(first,last){const rows=[];for(let n=first;n<=last;n++){const a=approximate(n),N=BigInt(n),S=10n**9n,C=10n**6n,E=1000001n,t=a.map((v,i)=>a.map((w,j)=>v*w*BigInt(Math.abs(i-j))));let c=null;for(let i=0;i<n;i++)for(let j=0;j<=i;j++){let v=0n;for(let k=0;k<n;k++)v+=t[i][k]<t[j][k]?t[i][k]:t[j][k];if(c===null||v<c)c=v;}const bound=c*C*C*10n**12n/(N*N*S*S*E*E);if(bound<380000000000n)throw Error('natural overlap '+n);rows.push([n,String(bound)]);}return rows;}
const path=require('node:path'),base=path.resolve(process.argv[2]);
const profile=require(path.join(base,'natural-profile/profile.json')),shape=require(path.join(base,'interpolation-shape.js')).verify;
const bins=[[100,199],[200,399],[400,699],[700,999],[1000,1499],[1500,1999],[2000,2499],[2500,2999]];
const out={finite:bins.map(([a,b])=>audit(profile,a,b)),directOverlap:directOverlap(100,149),from150shape:shape(profile,150,0),uniform:uniform(profile,shape)};
console.log(JSON.stringify(out));
