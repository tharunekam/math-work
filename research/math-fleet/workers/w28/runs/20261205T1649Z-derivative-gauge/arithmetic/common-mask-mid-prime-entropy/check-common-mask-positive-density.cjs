'use strict';
function main(){
 const weights=[1,1,2,3,4,7,9,15,27,41,81,203],grid=[1,3,9,27,81,243,729],scale=729,M=3;
 let chargedMax=0,debitMax=0;
 for(let mask=0;mask<1<<weights.length;mask++){
  const extra=weights.filter((_,i)=>(mask>>i)&1);let charged=0,debit=0;
  for(const a of grid){const h=extra.filter(w=>w<=a).reduce((s,w)=>s+w,0);debit+=h*(scale/a);if(h>M*a||extra.some(w=>a<w&&w<=3*a))charged++;}
  if(2*debit>3*extra.length*scale||2*M*charged>(2*M+3)*extra.length)throw Error('geometric charge');
  chargedMax=Math.max(chargedMax,charged);debitMax=Math.max(debitMax,debit);
 }
 const p=[3,5,7,11,13,17,19,23,29,31].map(BigInt),D=p.reduce((a,b)=>a*b,1n),N=1<<p.length;
 const prior=Array(N).fill(0n),mix=Array(N).fill(0n),hit=[],size=[],forced=[];let total=0n,inWindow=0n,predictors=0,histories=0;
 for(let m=0;m<N;m++){let rn=1n,den=1n,w=1n,n=0;for(let i=0;i<p.length;i++)if((m>>i)&1){den*=p[i];rn*=p[i]-1n;n++;}else w*=p[i]-1n;
  prior[m]=w;size[m]=n;hit[m]=59n*den<100n*rn&&100n*rn<65n*den;if(n===3)forced.push([m,D/den]);
 }
 for(const [s,sw]of forced)for(let m=0;m<N;m++)mix[m|s]+=sw*prior[m];
 for(let m=0;m<N;m++){const n=size[m],choose=BigInt(n*(n-1)*(n-2)/6);if(mix[m]!==D*prior[m]*choose)throw Error('Palm identity');total+=mix[m];if(hit[m])inWindow+=mix[m];}
 for(let i=0;i<p.length;i++)for(let h=0;h<(1<<i);h++){
  const r=3-size[h];if(r<=0)continue;let yes=0n,sum=0n;for(const [m,sw]of forced)if((m&((1<<i)-1))===h){sum+=sw;if((m>>i)&1)yes+=sw;}
  if(!sum)continue;const bracket=p.slice(i).reduce((s,v)=>s+D/v,0n)-BigInt(r-1)*(D/p[i]);
  if(yes*bracket*p[i]>sum*BigInt(r)*D)throw Error('conditional forced probability');predictors++;
 }
 const early=Array.from({length:16},()=>[0n,0n]);for(let m=0;m<N;m++){early[m&15][0]+=mix[m];if(hit[m])early[m&15][1]+=mix[m];}
 for(const [wm,we]of early)if(we){if(!wm||we>wm)throw Error('posterior early mass');histories++;}
 if(early.reduce((s,w)=>s+w[0],0n)!==total||early.reduce((s,w)=>s+w[1],0n)!==inWindow)throw Error('early marginal');
 return {geometricMasks:1<<weights.length,chargeScale:scale,maximumScaledDebit:debitMax,maximumExplainedIndices:chargedMax,primeMasks:N,forcedSubsets:forced.length,exactConditionalForcedBounds:predictors,positivePosteriorEarlyHistories:histories,exactPalmWindowMass:[String(inWindow),String(total)]};
}
module.exports={main};if(require.main===module)console.log(JSON.stringify(main(),null,2));
