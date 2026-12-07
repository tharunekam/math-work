// Node.js 18+. The five inputs are PARI ell2cover primitive quartics for n=8782.
import {verifyCovariants} from './covariants.mjs';

const cases=[[-24,[-60,16,-72,512,-27]],[-43,[-24983,40592,-68628,-81184,48676]],[-29,[-3104,-3028,-17454,-3298,7372]],[38,[2533,4648,12264,-10352,-9692]],[54,[-7,64,144,400,-668]]];
const homogeneous=(F,s,t)=>F.reduce((a,c,i)=>a+BigInt(c)*s**BigInt(4-i)*t**BigInt(i),0n);
const residue=(x,m)=>Number((x%BigInt(m)+BigInt(m))%BigInt(m));
const report=[];
for(const [j,F] of cases){
 const {G,B,normSquare,quarticSquare}=verifyCovariants(8782,j,F);
 if(B!=='1')throw Error('unexpected abscissa denominator');
 if(j===-43){
  const f=F.map(x=>BigInt(x)/43n),g=G.map(x=>BigInt(x)/1849n);
  if(F.some((x,i)=>BigInt(x)!==43n*f[i])||G.some((x,i)=>BigInt(x)!==1849n*g[i]))throw Error('contents');
  const roots=[];for(let s=0;s<=43;s++){const a=BigInt(s===43?1:s),b=BigInt(s===43?0:1);
   if(residue(homogeneous(f,a,b),43)===0){const h=residue(homogeneous(g,a,b),43);if(!h)throw Error('common projective zero');roots.push([Number(a),Number(b),h]);}
  }
  report.push({j,F,G,B,normSquare,quarticSquare,prime:43,projectiveClasses:44,roots,commonRoots:0});
 }else{
  const scale=BigInt(j===-24?16:j===-29?1:4),k=6n*BigInt(j)/scale,g=G.map(x=>BigInt(x)/scale);
  if(G.some((x,i)=>BigInt(x)!==scale*g[i])||k*scale!==6n*BigInt(j))throw Error('normalization');
  const hits=Array(8).fill(0);let primitive=0;for(let s=0n;s<8n;s++)for(let t=0n;t<8n;t++){
   if((s%2n)===0n&&(t%2n)===0n)continue;primitive++;
   for(let z=1n;z<8n;z+=2n)hits[residue(homogeneous(g,s,t)+k*z*homogeneous(F,s,t),8)]++;
  }
  if(hits[0])throw Error('surviving primitive point');
  report.push({j,F,G,B,normSquare,quarticSquare,prime:2,scale:String(scale),k:String(k),primitive,oddZ:4,normalizedResidueCounts:hits});
 }
}
console.log(JSON.stringify(report,null,2));
