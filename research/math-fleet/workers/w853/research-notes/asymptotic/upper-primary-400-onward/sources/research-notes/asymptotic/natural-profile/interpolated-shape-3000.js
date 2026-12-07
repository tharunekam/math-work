"use strict";
function verify(profile){
 const V=1000000000n,G=BigInt(profile.units),C=256,M=profile.cells,u=profile.values.map(BigInt),U=[],L=[];
 for(let a=0;a<C;a++){const w=u.slice(a*M/C,(a+1)*M/C);U[a]=w.reduce((a,b)=>a>b?a:b)+480n;L[a]=w.reduce((a,b)=>a<b?a:b)-480n;}
 const lower=L.map((la,a)=>L.map((lc,c)=>Number(V*la*lc*BigInt(Math.max(0,Math.abs(a-c)-1))/(G*G*BigInt(C*C)))));
 const ceil=(a,b)=>(a+b-1n)/b;
 // The constants below bound sqrt(2*3.65*.24/3000), D*q/n, and the midpoint error.
 const E=24167n,D=332n,one=1000000n;
 if(E*E*3000n*10000n<2n*365n*24n*one*one||D*3000n*10000n<414n*24n*one)throw Error("row penalty");
 const quad=1391875n; // 10^9*(4*2.55+2.55^2)/(4*3000) rounded up
 let min=V,max=0n,minPair=[],maxPair=[];
 for(let a=0;a<C;a++)for(let b=a;b<C;b++){
   let s=0;for(let k=0;k<C;k++)s+=Math.min(lower[a][k],lower[b][k]);
   const natural=(BigInt(s)-quad)*(one-32n)/one;
   const loss=ceil(V*(U[a]+U[b])*(E+D),2n*G*(one-16n));
   const ov=natural-loss;if(ov<min){min=ov;minPair=[a,b];}
   const w=BigInt(b-a+1)*100n+49n*BigInt(C),wden=100n*BigInt(C);
   const entry=ceil(V*U[a]*U[b]*(w<wden?w:wden)*one,G*G*wden*(one-32n));
   if(entry>max){max=entry;maxPair=[a,b];}
 }
 if(min<362000000n||max>4001000000n)throw Error("coarse shape inequality");
 return {fixedPointScale:String(V),coarseCells:C,minimumRawOverlap:String(min),minimumPair:minPair,maximumRawEntry:String(max),maximumPair:maxPair};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
