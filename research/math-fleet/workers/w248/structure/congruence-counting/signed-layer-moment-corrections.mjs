import {pathToFileURL} from 'node:url';
import dense from './positive-direction-integral-census.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
function weightedLayers(K,minN,dense,wordCount,maxN=Infinity){
 let a=0,b=1;for(let i=0;i<K+4;i++)[a,b]=[b,a+b];const limit=2*a-6,stride=2*limit+1;
 if(!Number.isSafeInteger(stride*stride))throw Error('endpoint packing');
 const groups=new Map(),plusW=new Uint32Array(limit+1),plusH=new Uint8Array(limit+1),opposite=new Map();let pointCount=0;
 function put(id,A){const h=Math.abs(id);if(plusW[h])return;
  const plus=wordCount(A),minus=A.includes(0)?wordCount(A.map(x=>-x)):plus;
  if(plus.signed>4294967295n||minus.signed>4294967295n)throw Error('word-count packing');plusW[h]=Number(plus.signed);plusH[h]=plus.h;if(minus.h!==plus.h||minus.signed!==plus.signed)opposite.set(h,[minus.h,Number(minus.signed)]);pointCount++;}
 function collect(n,key,i,A,j,B){let t=groups.get(n);if(!t){groups.set(n,t=new Map());}let members=t.get(key);
  if(members===undefined)t.set(key,(i+limit)*stride+j+limit);
  else if(typeof members==='number'){const u=Math.floor(members/stride),x=u-limit,y=members-u*stride-limit;
   if((i!==x&&i!==y)||(j!==x&&j!==y)){members=[x,y];if(!members.includes(i))members.push(i);if(!members.includes(j))members.push(j);t.set(key,members);}
  }else{if(!members.includes(i))members.push(i);if(!members.includes(j))members.push(j);}
  put(i,A);put(j,B);
 }
 const scan=dense(K,minN,0,2**20,collect,null,{acceptLevel:n=>n<=maxN});if(scan.levels.length)throw Error('double collection');
 const levels=[];for(const [n,group] of [...groups].sort((a,b)=>a[0]-b[0])){
  const delta=Array.from({length:K+1},()=>[0,0n,0n]);let largest=0;
  for(let members of group.values()){if(typeof members==='number'){const u=Math.floor(members/stride);members=[u-limit,members-u*stride-limit];}largest=Math.max(largest,members.length);
   for(const sign of [-1,1]){let first=K+1,mass=0n;
    for(const i of members){const id=Math.abs(i),v=sign*i<0?opposite.get(id):null,h=v?v[0]:plusH[id],w=BigInt(v?v[1]:plusW[id]);if(h>K)continue;
     delta[h][0]--;delta[h][1]-=w;delta[h][2]-=w*w;
     if(h<first){first=h;mass=w;}else if(h===first)mass+=w;
    }
    if(first<=K){delta[first][0]++;delta[first][1]+=mass;delta[first][2]+=mass*mass;}
   }
  }
  levels.push({n,projectiveClasses:group.size,largest,delta:delta.map(([k,w,v],r)=>[r,k,String(w),String(v)]).filter(([,k,w,v])=>k||w!=='0'||v!=='0')});
 }
 const {levels:ignored,...stats}=scan;return {stats,distinctIntegralEndpoints:pointCount,levels};
}
export function weightedSignedLayers(K,minN=1341,maxN=Infinity){return weightedLayers(K,minN,dense.denseCongruenceClasses,integralSignedWordCounts,maxN);}
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url)console.log(JSON.stringify(weightedSignedLayers(Number(process.argv[2]||25),Number(process.argv[3]||1341),Number(process.argv[4]||Infinity))));
