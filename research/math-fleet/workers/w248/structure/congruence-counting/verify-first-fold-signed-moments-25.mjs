import congruence from './integral-congruence-classes.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
function signedFirstFold(census,wordCount){
 const K=census.K,mod=(x,n)=>(x%n+n)%n,inv=([a,b,c,d])=>[d,-b,-c,a];
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
 const out=[];
 for(const [n,groups] of census.levels){
  const relators=new Map();let increment=0n,lost=0,largest=0,signedClasses=0,ordered=0;
  for(const [,members] of groups){
   const buckets=new Map();for(const item of members){const X=item.slice(0,4);
    for(const e of [-1,1]){const A=X.map(x=>e*x),v=wordCount(A);if(v.h>K)continue;
      if(v.h!==K)throw Error('collision is earlier than stated first fold');
      const key=A.map(x=>mod(x,n)).join();if(!buckets.has(key))buckets.set(key,[]);
      buckets.get(key).push({A,w:v.signed});}}
   for(const cls of buckets.values()){if(cls.length<2)continue;signedClasses++;lost+=cls.length-1;largest=Math.max(largest,cls.length);
    const mass=cls.reduce((s,x)=>s+x.w,0n);increment+=mass*mass-cls.reduce((s,x)=>s+x.w*x.w,0n);
    for(const a of cls)for(const b of cls)if(a!==b){const W=mul(a.A,inv(b.A)),key=W.join();
      if(key==='1,0,0,1'||W.some((t,i)=>mod(t-(i===0||i===3?1:0),n)))throw Error('signed kernel');
      let line=relators.get(key);if(!line){line={W,midpoints:0,strings:0n};relators.set(key,line);}
      line.midpoints++;ordered++;line.strings+=a.w*b.w;
    }
   }
  }
  let words=0n,multiplicities={};for(const {W,strings} of relators.values()){
    const v=wordCount(W);if(v.h!==2*K||v.signed!==strings)throw Error('direct relator count at '+n+' '+W+' '+v.h+' '+v.signed+' '+strings);
    words+=v.signed;const key=String(v.signed);multiplicities[key]=(multiplicities[key]||0)+1;
  }
  if(words!==increment)throw Error('second moment cross-check');
  out.push({n,signedClasses,largest,signedEndpointsLost:lost,orderedMidpointPairs:ordered,nonidentityRelators:relators.size,basedRelatorStrings:String(words),multiplicities});
 }
 return out;
}
function physicalMoments(n,K,maxVertices){
 const pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d,plus=(a,b)=>a+b>=n?a+b-n:a+b,minus=(a,b)=>a<b?a-b+n:a-b,neg=a=>a?n-a:0;
 const keys=new Float64Array(maxVertices),counts=new Float64Array(maxVertices),id=pack(1,0,0,1);
 keys[0]=id;counts[0]=1;const seen=new Map([[id,0]]);let begin=0,end=1,used=1;
 for(let r=1;r<=K;r++){for(let i=begin;i<end;i++){let k=keys[i],d=k%n;k=(k-d)/n;let c=k%n;k=(k-c)/n;let b=k%n,a=(k-b)/n;
   for(const z of [pack(b,neg(a),d,neg(c)),pack(neg(b),a,neg(d),c),pack(a,plus(b,a),c,plus(d,c)),pack(a,minus(b,a),c,minus(d,c))]){
    let j=seen.get(z);if(j===undefined){if(used>=maxVertices)throw Error('finite ball exceeds integral ball');seen.set(z,j=used++);keys[j]=z;}
    if(j>=end)counts[j]+=counts[i];
   }
  }begin=end;end=used;}
 let m=0n,v=0n;for(let i=begin;i<end;i++){if(!Number.isSafeInteger(counts[i]))throw Error('word count is not exact');let w=BigInt(counts[i]);m+=w;v+=w*w;}
 return {n,population:end-begin,geodesicStrings:String(m),secondMoment:String(v),seen:used};
}

function integralMoment(d){
 const q=[1n,-1n,-6n,2n,-12n,0n,8n],p=[1n,0n,-2n,42n,-121n,-18n,2n,-256n,200n,72n,-80n,32n],den=Array(10).fill(0n);
 for(let j=0;j<q.length;j++)for(let k=0;k<4;k++)den[j+k]+=q[j]*[1n,-3n,3n,-1n][k];
 const s=[];for(let i=0;i<=d;i++){let v=p[i]||0n;for(let j=1;j<den.length&&j<=i;j++)v-=den[j]*s[i-j];s.push(v);}return s[d];
}
const integral={population:785672,geodesicStrings:'447965538',secondMoment:String(integralMoment(25))};
const c=congruence.congruenceClasses(25,1341,0,30);
if(c.rowHeight*2>=31*1341||c.levels.length!==43)throw Error('primitive direction coverage');
const corrections=signedFirstFold(c,integralSignedWordCounts).map(r=>({...r,population:integral.population-r.signedEndpointsLost,finiteSecondMoment:String(BigInt(integral.secondMoment)+BigInt(r.basedRelatorStrings))}));
const physical=[1341,1388,1440,1658].map(n=>physicalMoments(n,25,2056900));
for(const v of physical){const r=corrections.find(x=>x.n===v.n);
 if(v.population!==(r?.population??integral.population)||v.geodesicStrings!==integral.geodesicStrings||v.secondMoment!==(r?.finiteSecondMoment??integral.secondMoment))throw Error('finite matrix check');}
console.log(JSON.stringify({K:25,minN:1341,integral,corrections,physical}));
