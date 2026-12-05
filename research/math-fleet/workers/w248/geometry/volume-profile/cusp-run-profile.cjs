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
 let min=D;const rate=x=>124000000n-down(139000000n,x);
 for(let i=0;i<1060;i++){let p0=BigInt(i)*500000n,p1=p0+500000n,Ehi=rate(p0),Elo=rate(p1)-1n;
  for(let j=0;j<64;j++){
   let lo=D+Elo*BigInt(j)/64n,hi=D+ceil(Ehi*BigInt(j+1),64n);
   let z=ceil(1000n*hi,6n*Elo),[ash,ang]=transc(z),v=lo-ceil(Ehi*ang,volLo);
   if(v<0n||up(p1,hi)>=D)throw Error('surface interval');
   const a=down(v,D-up(p1,v)),b=down(hi,D-up(p1,hi)),surface=down(down(407000000n,volLo),a<b?a:b);
   const cost=up(Ehi,side+ash),delta=surface-cost;if(delta<=0n)throw Error('projective profile '+[i,j,delta]);if(delta<min)min=delta;
  }
 }
 return min;
}
function signedProfile(){
 let margin=D;
 for(let i=0;i<1000;i++){let l=BigInt(i)*500000n,r=l+500000n,top=123700000n-down(139200000n,l);
   let v=300000n+down(200000n,l)-up(139000000n,up(r,up(top,top)));
   if(v<=0n)throw Error('signed quadratic');if(v<margin)margin=v;}
 return margin;
}

const {q,one,check,atanPartial,smallLevels,integralPrefix,expLower}=require('./verify.cjs');
function preparation(){
 const a=(n,k)=>atanPartial(q(1,n),k),low=q(16).mul(a(5,12)).sub(q(4).mul(a(239,7))),high=q(16).mul(a(5,13)).sub(q(4).mul(a(239,6)));
 check(q(piLo,D).lt(low)&&high.lt(q(piHi,D)));check(1099000000n<side);
 const sideS=logUp(3n,1n);check(sideS<side); // exact lengths also compare directly: 3 < sqrt(48).
}
function rankBounds(){
 const rate=x=>q(1237,10000).sub(q(1392,10000).mul(x)),phi=x=>x.mul(one.add(rate(x))),scale=1000000000;
 let u=scale/2,prod=one;const upper=[u],K=[rate(q(1,2))];
 for(let i=1;i<=26;i++){let l=0,r=u;while(r-l>1){const m=Math.floor((l+r)/2);if(phi(q(m,scale)).lt(q(u,scale)))l=m;else r=m;}
 u=r;check(!phi(q(u,scale)).lt(q(upper.at(-1),scale)));upper.push(u);prod=prod.mul(one.add(rate(q(u,scale))));K.push(K[0].mul(prod));}
 check(one.lt(K[23].mul(q(606,233))));check(one.lt(K[25].mul(q(2311,1156))));
 const init=[1,4,11,20,32,52,84,136,220,356,576];for(let i=0;i<init.length;i++)check(q(init[i]).lt(K[i+12].mul(q(2424))));
 const weights=upper.slice(1).map(u=>1123700n-ceil(139200n*BigInt(u),1000000000n));
 const W=t=>weights.slice(0,t).reduce((a,b)=>a*b,1n);
 check(541n*606n*W(23)>10000n*233n*1000000n**23n);
 check(541n*2311n*W(25)>10000n*1156n*1000000n**25n);
 return weights.map(Number);
}
function modeUpper(){
 const rate=q(11661,100000),t=rate;let power=one;
 for(let j=1;j<=10;j++)power=power.mul(t).div(q(j));
 const expHi=expLower(t,10).add(power.mul(t).div(q(11)).div(one.sub(t.div(q(12)))));
 check(expHi.lt(q(112368608,100000000)));
 const c=q(65316,10000),h=q(439778743,1000000000);
 check(c.add(q(3).sub(c.mul(h)).div(rate)).lt(q(76254,10000)));
}
function validate(){
 preparation();const min=projectiveGrid(),margin=signedProfile(),weights=rankBounds();modeUpper();integralPrefix();
 smallLevels((n,g)=>{let b=g[0],a=0,total=g.reduce((i,j)=>i+j);while(2*b<total)b+=g[++a];
   for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){if(j<=a&&j-i>=24)check(g[i]<g[j]);if(a<=i&&j-i>=28)check(g[i]>g[j]);}});
 return {projectiveGridMargin:min.toString(),signedMargin:margin.toString(),scale:D.toString(),weights,early:24,late:28,window:51};
}
if(require.main===module)console.log(JSON.stringify(validate()));
