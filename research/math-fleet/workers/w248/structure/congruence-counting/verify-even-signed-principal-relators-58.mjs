import dense from './positive-direction-integral-census.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
import {readFileSync} from 'node:fs';
const read=n=>JSON.parse(readFileSync(new URL('./'+n,import.meta.url),'utf8'));
function evenMidpointInventory(levels,lo,hi,denseFn,wordCount){
 const levelsNew=levels.filter(r=>r.n>=lo&&r.n<=hi&&r.delta[0][0]===29),need=new Map(levelsNew.map(x=>[x.n,x.delta[0]]));
 const z=denseFn(29,lo,0,2**20,null,null,{acceptLevel:n=>need.has(n)}),rows=[];
 const inv=([a,b,c,d])=>[d,-b,-c,a],mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
 for(const [n,groups] of z.levels){const mod=v=>(v%n+n)%n,relators=new Map();let endpoints=0,ordered=0,strings=0n;
  for(const [,members] of groups){const by=new Map();for(const x of members)for(const s of [-1,1]){const A=x.slice(0,4).map(t=>t*s),w=wordCount(A);if(w.h>29)continue;
   const k=A.map(mod).join();let v=by.get(k);if(!v)by.set(k,v=[]);v.push({A,w:w.signed,h:w.h});}
   for(const B of by.values()){if(B.length<2)continue;if(B.some(v=>v.h!==29))throw Error('early collision');endpoints++;
    for(const u of B)for(const v of B)if(u!==v){const W=mul(u.A,inv(v.A)),key=W.join();
     if(W.some((x,i)=>mod(x)!==(i===0||i===3?1:0))||key==='1,0,0,1')throw Error('signed kernel');
     let r=relators.get(key);if(!r)relators.set(key,r={W,count:0n,midpoints:0});r.midpoints++;r.count+=u.w*v.w;strings+=u.w*v.w;ordered++;
    }
   }
  }
  const distribution={},midpointDistribution={};
  for(const {W,count,midpoints}of relators.values()){const v=wordCount(W);if(v.h!==58||v.signed!==count)throw Error('independent integral shortest count');
   distribution[count]=(distribution[count]||0)+1;midpointDistribution[midpoints]=(midpointDistribution[midpoints]||0)+1;}
  if(strings!==BigInt(need.get(n)[3]))throw Error('second-moment disagreement');
  const samples=[2294,2378,2420,4262,5476].includes(n)?[...relators.values()].map(r=>({W:r.W,strings:String(r.count),midpoints:r.midpoints})):undefined;
  rows.push({n,endpoints,ordered,integralRelators:relators.size,strings:String(strings),distribution,midpointDistribution,...(samples?{matrices:samples}:{})});
 }
 if(rows.length!==need.size)throw Error('missing first relation');return {lo,hi,rows};
}
const names=["signed-moments-r29-levels-1341-1440.json","signed-moments-r29-levels-1441-1580.json","signed-moments-r29-levels-1581-1800.json","signed-moments-r29-levels-1801-2300.json","signed-moments-r29-levels-2301-3300.json","signed-moments-r29-levels-3301-5000.json","signed-moments-r29-levels-5001-10232.json"];
const all=names.flatMap(n=>read(n).levels);
console.log(JSON.stringify(evenMidpointInventory(all,Number(process.argv[2]||2294),Number(process.argv[3]||5476),dense.denseCongruenceClasses,integralSignedWordCounts)));
