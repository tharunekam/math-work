import fs from 'node:fs';
import { firstSieve } from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import { balancedOrbits } from '../../../../projective-grids/balanced-pell-orbits.mjs';
const src=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const low=Number(process.argv[3]||0),high=Number(process.argv[4]||src.survivors.length);
const sf=n=>{let d=1;for(let j=2;j*j<=n;j++){let v=0;while(n%j===0){n/=j;v++;}if(v%2)d*=j;}return d*n;};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const fin=(a,b)=>a/gcd(a,b)*(b/gcd(a,b));
function period(d){let u=0,v=1,w=Math.floor(Math.sqrt(d)),z=w;let st=0;do{u=v*z-u;v=(d-u*u)/v;z=Math.floor((w+u)/v);st++;}while(z!==2*w);return st;}
for(let i=low;i<high;i++){
 const [A,B,H,Ds,g]=src.survivors[i];const X=H.map(h=>h/g);const kl=X.map((u,j)=>fin(sf(u),Ds[j]));
 const guide=[];
 for(let j=0;j<6;j++)for(let k=j+1;k<6;k++){const D=fin(kl[j],kl[k]);if(D===1)continue;guide.push([period(D),D,X[k]-X[j],j,k]);}
 guide.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
 let result,err;
 for(const [per,d,gap,j,k] of guide){
  const others=[0,1,2,3,4,5].filter(t=>t!==j&&t!==k&&kl[t]!==kl[j]&&kl[t]!==kl[k]);
  if(!others.length)continue;
  others.sort((a,b)=>Math.min(fin(kl[j],kl[a]),fin(kl[k],kl[a]))-Math.min(fin(kl[j],kl[b]),fin(kl[k],kl[b])));
  const o=others[0],idx=[j,k,o,...[0,1,2,3,4,5].filter(t=>t!==j&&t!==k&&t!==o)];
  const fields=[d,fin(kl[j],kl[o]),fin(kl[k],kl[o])];
  const row={X:idx.map(t=>X[t]),ds:idx.map(t=>Ds[t]),D:fields.map(String),per:[0,1,1]};
  try{result=firstSieve(row,65000,850,100000,balancedOrbits); result={idx,fields,...result};break;}
  catch(e){err=String(e);}
 }
 if(!result){console.log(JSON.stringify({i,error:err||'no pair'}));continue;}
 console.log(JSON.stringify({i,control_limit:g*B,...result}));
}
