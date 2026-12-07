import {pathToFileURL} from 'node:url';
import dense from './positive-direction-integral-census.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
function weightedLayers(K,minN,dense,wordCount){
 const groups=new Map(),words=new Map();
 function put(id,A){const h=Math.abs(id);if(words.has(h))return;
  const plus=wordCount(A),minus=A.includes(0)?wordCount(A.map(x=>-x)):plus;
  words.set(h,[plus.h,plus.signed,minus.h,minus.signed]);}
 function collect(n,key,i,A,j,B){let t=groups.get(n);if(!t){groups.set(n,t=new Map());}let members=t.get(key);
  if(!members){t.set(key,members=[i,j]);}else{if(!members.includes(i))members.push(i);if(!members.includes(j))members.push(j);}
  put(i,A);put(j,B);
 }
 const scan=dense(K,minN,0,2**20,collect);if(scan.levels.length)throw Error('double collection');
 const levels=[];for(const [n,group] of [...groups].sort((a,b)=>a[0]-b[0])){
  const delta=Array.from({length:K+1},()=>[0,0n,0n]);let largest=0;
  for(const members of group.values()){largest=Math.max(largest,members.length);
   for(const sign of [-1,1]){let first=K+1,mass=0n;
    for(const i of members){const at=words.get(Math.abs(i)),offset=sign*i>0?0:2,h=at[offset],w=at[offset+1];if(h>K)continue;
     delta[h][0]--;delta[h][1]-=w;delta[h][2]-=w*w;
     if(h<first){first=h;mass=w;}else if(h===first)mass+=w;
    }
    if(first<=K){delta[first][0]++;delta[first][1]+=mass;delta[first][2]+=mass*mass;}
   }
  }
  levels.push({n,projectiveClasses:group.size,largest,delta:delta.map(([k,w,v],r)=>[r,k,String(w),String(v)]).filter(([,k,w,v])=>k||w!=='0'||v!=='0')});
 }
 const {levels:ignored,...stats}=scan;return {stats,distinctIntegralEndpoints:words.size,levels};
}
export function weightedSignedLayers(K,minN=1341){return weightedLayers(K,minN,dense.denseCongruenceClasses,integralSignedWordCounts);}
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url)console.log(JSON.stringify(weightedSignedLayers(Number(process.argv[2]||25),Number(process.argv[3]||1341))));
