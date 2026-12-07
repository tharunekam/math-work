import dense from './positive-direction-integral-census.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL('./'+name,import.meta.url),'utf8'));
function oddFirstRelation(census,wordCount){
 const R=census.K,mod=(x,n)=>(x%n+n)%n,inv=([a,b,c,d])=>[d,-b,-c,a],mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];const rows=[];
 for(const [n,groups] of census.levels){
  let lost=0n,words=0n,ordered=0,finiteEndpoints=0;const relators=new Map();
  for(const [,members] of groups){const signed=new Map();for(const x of members)for(const sign of [-1,1]){const A=x.slice(0,4).map(y=>sign*y),s=wordCount(A);if(s.h>R)continue;
    const key=A.map(y=>mod(y,n)).join();if(!signed.has(key))signed.set(key,[]);signed.get(key).push({A,h:s.h,w:s.signed});}
   for(const cls of signed.values()){if(cls.length<2)continue;const small=cls.filter(x=>x.h<R);if(!small.length)continue;
    if(small.length!==1||small[0].h!==R-1)throw Error('fold before claimed radius');finiteEndpoints++;
    const v=small[0];for(const u of cls)if(u.h===R){const W=mul(u.A,inv(v.A)),key=W.join();
      if(key==='1,0,0,1'||W.some((z,i)=>mod(z-(i===0||i===3?1:0),n)))throw Error('signed residue');
      const h=relators.get(key)||{W,count:0n,midpoints:0};h.count+=u.w*v.w;h.midpoints++;relators.set(key,h);
      lost+=u.w;words+=u.w*v.w;ordered++;}
   }
  }
  const distribution={};for(const {W,count}of relators.values()){const v=wordCount(W);if(v.h!==2*R-1||v.signed!==count)throw Error('independent shortest relator mismatch');
   const label=String(count);distribution[label]=(distribution[label]||0)+1;}
  rows.push({n,length:2*R-1,finiteEndpoints,orderedMidpointPairs:ordered,shortenedStrings:String(lost),integralRelators:relators.size,basedShortestStrings:String(words),distribution});
 }return rows;
}

const index=read('signed-moments-through-28-index.json'),levels=index.shards.flatMap(read),odds=new Set();
for(const row of levels){const [r,k,m]=row.delta[0];if(k>=0)throw Error('first rank lost no endpoints');if(BigInt(m)<0n)odds.add(row.n);}
const c=dense.denseCongruenceClasses(28,1341,0,100,null,null,{acceptLevel:n=>odds.has(n)});
const odd=oddFirstRelation(c,integralSignedWordCounts),classes=levels.map(row=>{const [r,,w,v]=row.delta[0],early=BigInt(w)<0n;
 const h=early?odd.find(x=>x.n===row.n):null;if(early&&(!h||r!==28||h.shortenedStrings!==String(-BigInt(w))))throw Error('odd midpoint');
 return {n:row.n,length:2*r-(early?1:0),basedShortestStrings:early?h.basedShortestStrings:v};});
if(classes.length!==1756||odd.length!==3)throw Error('coverage');console.log(JSON.stringify({classes,odd}));
