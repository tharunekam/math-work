'use strict';
// All enclosure integers represent multiples of 10^-9 unless noted.
const D=1000000000n, floor=(a,b)=>a/b,ceil=(a,b)=>(a+b-1n)/b,up=(a,b)=>ceil(a*b,D),down=(a,b)=>floor(a*b,D);
const piLo=3141592653n,piHi=3141592654n,volLo=piLo/3n;
function rootCeil(a){let l=0n,r=1n;while(r*r<a)r*=2n;while(r-l>1n){let x=(r+l)/2n;if(x*x>=a)r=x;else l=x;}return a===0n?0n:r;}
function series(num,den){
 const z=ceil((num-den)*D,num+den),zz=up(z,z);let v=z,sum=0n;
 for(let i=0;i<16;i++){sum+=ceil(v,BigInt(2*i+1));v=up(v,zz);}
 return 2n*sum+ceil(3n*v,33n);
}
const ln2=series(2n,1n);
function logUp(num,den){let k=0n;while(num>=2n*den){k++;den*=2n;}return k*ln2+series(num,den);}
const side=ceil(logUp(48n,1n),2n); // log(12/sqrt(3)).
const table=new Map();
function transc(j){
 if(table.has(j))return table.get(j);
 const x=j*1000000n; // upper endpoint j/1000.
 if(x<D)throw Error('atan parameter');
 const zlo=(x-D)*D/(x+D),zhi=ceil((x-D)*D,x+D),z2lo=down(zlo,zlo),z2hi=up(zhi,zhi);
 let l=zlo,h=zhi,at=0n;
 for(let i=0;i<=26;i++){at+=i%2===0?ceil(h,BigInt(2*i+1)):-floor(l,BigInt(2*i+1));l=down(l,z2lo);h=up(h,z2hi);}
 at+=ceil(piHi,4n);
 const a=logUp(x+rootCeil(D*D+x*x),D);
 const out=[a,at];table.set(j,out);return out;
}
function projectiveGrid(){
 let min=D;const rate=x=>{const a=135400000n-down(150000000n,x),b=146800000n-down(173000000n,x);return a<b?a:b;};
 for(let i=0;i<2120;i++){let p0=BigInt(i)*250000n,p1=p0+250000n,Ehi=rate(p0),Elo=rate(p1)-1n;
  for(let j=0;j<128;j++){
   let lo=D+Elo*BigInt(j)/128n,hi=D+ceil(Ehi*BigInt(j+1),128n);
   let z=ceil(1000n*hi,6n*Elo),[ash,ang]=transc(z),v=lo-ceil(Ehi*ang,volLo);
   if(v<0n||up(p1,hi)>=D)throw Error('surface interval');
   const a=down(v,D-up(p1,v)),b=down(hi,D-up(p1,hi)),surface=down(down(430000000n,volLo),a<b?a:b);
   const cost=up(Ehi,side-32500000n+ash),delta=surface-cost;if(delta<min)min=delta;
  }
 }
 return min;
}
function slopesAndCorner(){
 const sh=487500000n;
 const u=rootCeil(3n*sh*sh)/2n+1n,v=u+rootCeil(D*D+u*u),h=1600000000n;
 const length=4n*(h-v)*D/(h+v); // twice log(h/v), bounded below by its first atanh term.
 const loss=length-up(430000000n,ceil(up(sh,sh),2n));
 if(loss<=65000000n||logUp(3n,1n)+97500000n>=side||64n>=75n)throw Error('corner');
 let margin=D;const rate=x=>135050000n-down(150850000n,x);
 for(let i=0;i<5000;i++){
  const l=BigInt(i)*100000n,r=l+100000n,R=rate(l),excess=up(23000000n,up(r,D+R))-11400000n;
  const corr=excess>0n?ceil(up(D+R,excess),2n):0n;
  const d=350000n+down(850000n,l)-up(150000000n,up(r,up(R,R)))-corr;
  if(d<margin)margin=d;
 }
 if(margin<=0n||up(D/2n,D+rate(D/2n))>530000000n)throw Error('signed profile');
 return {cornerGain:loss.toString(),signedMargin:margin.toString()};
}
const {q,one,check,expLower,smallLevels,integralPrefix}=require('./verify.cjs');
function transfer(){
 const rate=x=>q(13505,100000).sub(q(15085,100000).mul(x)),phi=x=>x.mul(one.add(rate(x))),scale=1000000000;
 let u=scale/2,prod=one;const K=[rate(q(1,2))],weights=[];
 for(let i=0;i<23;i++){const prev=q(u,scale);let l=0,r=u;while(r-l>1){let m=Math.floor((l+r)/2);if(phi(q(m,scale)).lt(prev))l=m;else r=m;}
  u=r;check(!phi(q(u,scale)).lt(prev));prod=prod.mul(one.add(rate(q(u,scale))));K.push(K[0].mul(prod));weights.push(Number(1135050n-ceil(150850n*BigInt(u),D)));
 }
 check(one.lt(K[20].mul(q(606,233))));check(one.lt(K[22].mul(q(2311,1156))));
 const init=[1,4,11,20,32,52,84,136,220,356,576];for(let i=0;i<init.length;i++)check(q(init[i]).lt(K[i+9].mul(q(2424))));
 const z=q(12665,100000);let t=one;for(let j=1;j<=10;j++)t=t.mul(z).div(q(j));
 const expHi=expLower(z,10).add(t.mul(z).div(q(11)).div(one.sub(z.div(q(12)))));
 check(expHi.lt(one.add(rate(q(1,10000)))));
 const w=i=>weights.slice(0,i).reduce((v,k)=>v*BigInt(k),1n);
 check(59625n*606n*w(20)>1000000n*233n*1000000n**20n);check(59625n*2311n*w(22)>1000000n*1156n*1000000n**22n);
 integralPrefix();smallLevels((n,g)=>{let v=g[0],a=0,N=g.reduce((x,y)=>x+y);while(2*v<N)v+=g[++a];
 for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){if(j<=a&&j-i>=21)check(g[i]<g[j]);if(i>=a&&j-i>=25)check(g[i]>g[j]);}});
 return weights;
}
function certificate(){const numerical=projectiveGrid();if(numerical<=0n)throw Error('projective margin');
 return {projectiveMargin:numerical.toString(),...slopesAndCorner(),early:21,late:25,weights:transfer()};}
if(require.main===module)console.log(JSON.stringify(certificate()));
