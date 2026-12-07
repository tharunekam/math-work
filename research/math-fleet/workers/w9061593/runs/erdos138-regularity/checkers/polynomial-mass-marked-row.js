"use strict";
function run(){
 const t=4096n,theta=4096n,E=4194304n,be=t+2n;
 const K=2n+2n*be+6n*(theta+1n),V=14n*K,kap=V+2n,A=463100n,hh=2n*t+kap+2n;
 if(K!==32780n||V!==458920n||kap!==458922n||hh!==467116n||A<kap+be+1n||E-1n<8n*A)throw Error('high purity budget');
 const d=133n,u=68n;if(8n+d*hh>=2n**26n||d*A>=2n**26n||u*t+3n*d*A+10n>=2n**28n)throw Error('physical output powers');
 let spectra=0,positive=0,nonconstant=0,projected=0,multivalued=0;const p=3;
 for(let a=1;a<=7;a++)for(let b=1;b<=7;b++)for(let c=1;c<=7;c++){
  const z=[BigInt(a),BigInt(b),BigInt(c)].map(x=>x*2n**30n),m=[z[0]+1n,z[1],z[2]],cap=8n*2n**30n;
  const sum=z.reduce((s,v)=>s+v,0n),mean=m.reduce((s,v)=>s+v,0n),S=z[0]**2n+z[1]**2n+z[2]**2n-z[0]*z[1]-z[1]*z[2]-z[0]*z[2];
  const M=m[0]**2n+m[1]**2n+m[2]**2n-m[0]*m[1]-m[1]*m[2]-m[0]*m[2];
  const strong=256n*3n*cap*S>=mean**3n;if(strong&&1024n*3n*cap*M<mean**3n)throw Error('raw perturbation not visible');
  spectra++;if(S)nonconstant++;for(let d=0;d<p;d++){if(strong&&d!==0)continue;let v=0n;
   for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let w=0;w<p;w++)v+=z[x]*z[y]*z[w]*z[(x+y-w-d+6)%p];
   if(v<=0n)throw Error('fourfold core positivity');positive++;}
 }
 for(let mask=1;mask<512;mask++){const C=[];for(let z=0;z<9;z++)if((mask>>z)&1)C.push(z);const P=new Set(C.map(v=>v%3)),D=new Set();
  for(const x of C)for(const y of C)D.add((x%3-y%3+3)%3+3*((Math.floor(x/3)-Math.floor(y/3)+3)%3));
  if(C.length>D.size)throw Error('right atom cutoff introduced');
  let mass=0;for(const x of P){const n=C.filter(v=>v%3===x).length;mass+=(n+1)/(n+2);}
  if(mass>P.size||C.length*mass>D.size*P.size)throw Error('projection ratio');projected++;if(P.size<C.length)multivalued++;
 }
 return {fixedLeftSamples:Number(t),upperDifferenceExponent:Number(K),upperVerticalExponent:Number(V),upperOriginCost:Number(hh),
  fourthPowerSpectralTransfers:spectra,nonconstantCoreRows:nonconstant,trueFourfoldPositiveShifts:positive,allJointGraphs:projected,multivaluedJointGraphs:multivalued};
}
if(typeof module!=="undefined")console.log(JSON.stringify(run(),null,2));
