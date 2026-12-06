import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {integerSquareRoot} from './verify.mjs';

function growIntegralMarks(abc,initial,maximumRounds=5) {
  const [a,b,c]=abc,S1=a+b+c,S2=a*b+a*c+b*c,S3=a*b*c;
  const points=new Map,added=[],tangents=new Set,chords=new Set;
  function record(x,source) {
    if(x<0n||points.has(x))return;
    const n=(1n+a*x)*(1n+b*x)*(1n+c*x),y=integerSquareRoot(n);
    if(y*y!==n)throw Error('Invalid group candidate');
    points.set(x,y);if(source)added.push({x:String(x),y:String(y),source});
  }
  record(0n);for(const value of initial)record(BigInt(value));
  function projected(n,d,source) {
    if(!d)return;
    if(n%d===0n)record(n/d,source);
    for(let i=0;i<3;i++) {
      const h=abc[i],j=abc[(i+1)%3],k=abc[(i+2)%3];
      const m=(h-j-k)*d-j*k*n,q=j*k*(h*n+d);
      if(q&&m%q===0n)record(m/q,[...source,'torsion',i]);
    }
  }
  let round=0;
  for(;round<maximumRounds;round++) {
    const old=[...points];
    for(let i=0;i<old.length;i++){
      const [x,y]=old[i];
      if(!tangents.has(x)){
        tangents.add(x);projected(x,1n,['point',String(x)]);
        const m=3n*S3*x*x+2n*S2*x+S1,d=(2n*y)**2n;
        projected(m*m-(S2+2n*S3*x)*d,S3*d,['double',String(x)]);
      }
      for(let j=i+1;j<old.length;j++){
        const [z,w]=old[j],key=[x,z].join(',');
        if(chords.has(key))continue;
        chords.add(key);const d=(z-x)**2n;
        for(const sign of [-1n,1n]){
          const m=w+sign*y;projected(m*m-(S2+S3*(x+z))*d,S3*d,['chord',String(x),String(z),String(sign)]);
        }
      }
    }
    if(old.length===points.size)break;
  }
  return {stabilized:round<maximumRounds,round,added,marks:[...points.keys()].filter(x=>x>0n).sort((a,b)=>a<b?-1:1).map(String)};
}
function inspectHalves(abc,marks) {
  const [a,b,c]=abc,roots=[a*b,a*c,b*c],S2=roots[0]+roots[1]+roots[2],S3=a*b*c;
  const xs=[0n,...new Set(marks.map(BigInt))],ys=xs.map(x=>integerSquareRoot((1n+a*x)*(1n+b*x)*(1n+c*x)));
  const known=new Set(xs),extra=new Map;
  let chords=0,divisible=0,halfCoordinates=0,translatedCoordinates=0;
  function inspect(n,d) {
    if(n<=0n||n%d)return;
    const x=n/d;if(known.has(x)||extra.has(x))return;
    const z=(1n+a*x)*(1n+b*x)*(1n+c*x),y=integerSquareRoot(z);
    if(y*y!==z)throw Error('Invalid translated half');
    extra.set(x,[String(x),String(y)]);
  }
  for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){
    const x=xs[i],z=xs[j],delta=x-z,q=delta<0n?-delta:delta,D=q*q;
    if(!D)continue;
    for(const sign of [-1n,1n]){
      chords++;const slope=ys[j]+sign*ys[i],N=slope*slope-(S2+S3*(x+z))*D,R=[];
      for(const root of roots){
        const h=N+root*D;if(h<0n)break;
        const s=integerSquareRoot(h);if(s*s!==h)break;R.push(s);
      }
      if(R.length!==3)continue;
      divisible++;const [p,r,s]=R;
      for(const h of [-1n,1n])for(const k of [-1n,1n]){
        halfCoordinates++;
        const t=h*r,w=k*s,K=N+p*t+p*w+t*w,Y=(p+t)*(p+w)*(t+w);
        inspect(K,D*S3);
        for(let l=0;l<xs.length;l++){
          const Xp=S3*xs[l],d=Xp*D-K;if(!d)continue;
          const d2=d*d,offset=((S2+Xp)*D+K)*d2,den=S3*D*d2;
          for(const eps of [-1n,1n]){
            translatedCoordinates++;const rise=S3*ys[l]*q*D+eps*Y;inspect(rise*rise-offset,den);
          }
        }
      }
    }
  }
  return {chords,divisible,halfCoordinates,translatedCoordinates,extra:[...extra.values()]};
}
export function extendModels(models) {
  const before={},after={},promoted=[],strong=[];
  let stabilized=0,regular=0,maxRound=0,halfAdded=0,chords=0,divisible=0,halfCoordinates=0,translatedCoordinates=0;
  for(const [key,known] of models) {
    const abc=key.split(','),cs=abc.map(BigInt),g=growIntegralMarks(cs,known),h=inspectHalves(cs,g.marks);
    if(g.stabilized)stabilized++;
    maxRound=Math.max(maxRound,g.round);before[known.size]=(before[known.size]??0)+1;
    for(const x of g.added){promoted.push([abc,x.x,x.y,x.source]);if(x.source.join()==='point,0,torsion,2')regular++;}
    halfAdded+=h.extra.length;chords+=h.chords;divisible+=h.divisible;
    halfCoordinates+=h.halfCoordinates;translatedCoordinates+=h.translatedCoordinates;
    const marks=[...g.marks,...h.extra.map(t=>t[0])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
    after[marks.length]=(after[marks.length]??0)+1;if(marks.length>=4)strong.push({abc,marks});
  }
  promoted.sort((a,b)=>a[0].join()<b[0].join()?-1:1);
  strong.sort((a,b)=>a.abc.join()<b.abc.join()?-1:1);
  return {curves:models.size,stabilized,maxRound,regular,groupAdded:promoted.length,halfAdded,chords,divisible,
    halfCoordinates,translatedCoordinates,before,after,strong,promoted};
}

function commonModels(baseRows,pairRows) {
  const all=new Map,gcd=(a,b)=>b?gcd(b,a%b):a;
  function accept(cs,u,v,extras) {
    for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++){
      const h=gcd(cs[i],cs[j]);for(let k=j+1;k<cs.length;k++){
        const g=gcd(h,cs[k]),key=[cs[i]/g,cs[j]/g,cs[k]/g].join(',');
        let m=all.get(key);if(!m){m=new Set();all.set(key,m);}
        m.add(String(u*g));m.add(String(v*g));
      }
    }
    for(const e of extras)all.get(e.abc.join()).add(String(e.x));
  }
  for(const r of pairRows)accept(r.coefficients.map(BigInt),BigInt(r.u),BigInt(r.v),r.extras);
  for(const r of baseRows){
    const B=BigInt(r.B),cs=[];let p=0n,c=1n;
    for(let i=0;i<r.count;i++){cs.push(c);[p,c]=[c,(B*B-2n)*c-p+1n];}
    accept(cs,BigInt(r.fixed[0]),BigInt(r.fixed[1]),r.extras);
  }
  return all;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8')).rows;
  const result=extendModels(commonModels(read('common-base-checks.json'),read('small-input-pair-checks.json')));
  const digest=createHash('sha256').update(JSON.stringify(result.promoted)).digest('hex');
  delete result.promoted;
  if(result.curves!==221448||result.stabilized!==221448||result.regular!==2516||result.groupAdded!==2516||
    result.halfAdded!==0||result.divisible!==1328688||result.halfCoordinates!==5314752||
    result.translatedCoordinates!==31953194||result.chords!==1344484||
    digest!=='f1544895dce0853c4a3f7ab6837fc517e1710005237ac073ffd5d9d7c268193a')
    throw Error('Group extension verification failed');
  console.log(JSON.stringify({...result,positiveInputDigest:digest}));
}
