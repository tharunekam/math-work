import {readFileSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function completeFirstFactor(row,cap,reflected=false){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 const fs=n=>{const v=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){v.push(p);while(n%p===0)n/=p;}if(n>1)v.push(n);return v;};
 function sqrt(n){if(n<=1n)return n;let h=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const l=(h+n/h)>>1n;if(l>=h)return h;h=l;}}
 const [a,b,c]=row.map(BigInt),h=gcd(c*(b-a),b*(c-a)),q=b*(c-a)/h,p=reflected?q-c*(b-a)/h:c*(b-a)/h,K=q-p,rad=[...new Set([row[2],row[1]-row[0],row[1],row[2]-row[0],row[0],row[2]-row[1]].flatMap(fs))];
 const fc=new Map();let v=p*q;for(const u of rad){let n=0;while(v%BigInt(u)===0n){n++;v/=BigInt(u);}if(n)fc.set(u,n);}if(v!==1n)throw Error('shape factorization');
 const small=new Uint32Array(cap+1);for(let n=2;n<=cap;n++)if(!small[n])for(let j=n;j<=cap;j+=n)if(!small[j])small[j]=n;
 const mods=[64,63,65,11,17,19,23,29,31],sq=mods.map(m=>new Set(Array.from({length:m},(_,i)=>i*i%m)));
 let tracked=new Map(),divTests=0,jTests=0,integerPairs=0,squareTests=0,testedM=0;
 for(let m0=1;m0<=cap;m0++){testedM++;const m=BigInt(m0),i=m+1n,pm=p*m,qm=q*m,H=(pm-1n)/K,f=new Map(fc);let w=m0;while(w>1){const z=small[w];f.set(z,(f.get(z)||0)+2);w/=z;}
 const factors=[...f],nd=factors.reduce((s,[u,e])=>s*(e+1),1);
 function verify(b,D){const v=pm*b;if(v%D)return;const cc=v/D,j=b+1n,k=cc+1n;integerPairs++;const N=i*j*k;for(let s=0;s<mods.length;s++)if(!sq[s].has(Number(N%BigInt(mods[s]))))return;squareTests++;const y=sqrt(N);if(y*y!==N)return;const x=gcd(m,gcd(b,cc));if(b<=m||cc<=b)throw Error('ordering');const A=[m/x,b/x,cc/x].join('/');if(!tracked.has(A))tracked.set(A,[]);tracked.get(A).push([String(x),String(y)]);}
 if(H<=BigInt(nd)){for(let l=1n;l<=H;l++){jTests++;verify(m+l,pm-K*l);}}
 else{function rec(n,D){if(D>=pm)return;if(n===factors.length){divTests++;if((qm-D)%K===0n)verify((qm-D)/K,D);return;}const [p,e]=factors[n],b=BigInt(p);for(let k=0;k<=e&&D<pm;k++,D*=b)rec(n+1,D);}rec(0,1n);}
 }
 return {seed:row,reflected,shape:[String(p),String(q)],maxAX:cap,divisorCandidates:divTests,directCandidates:jTests,integerPairs,squareTests,successes:[...tracked]};}

export function verifyMarkedBound(data,solve=genericCover){
 const byShape=new Map(data.rows.map(r=>[r.shape.join('/'),r])),found=new Set;let incidences=0,integerPairs=0;
 for(const seed of data.sources)for(const mirrored of [false,true]){
  const r=completeFirstFactor(seed,data.firstProductCap,mirrored),key=r.shape.join('/'),s=byShape.get(key);
  if(!s||JSON.stringify(s.models)!==JSON.stringify(r.successes)||s.integerPairs!==r.integerPairs||s.seed.join('/')!==seed.join('/'))throw Error('shape branch '+key);
  byShape.delete(key);integerPairs+=r.integerPairs;
  for(const [k,pts] of r.successes){found.add(k);incidences+=pts.length;}
 }
 const distribution={};let total=0;
 for(const rec of data.fibers){const k=rec.abc.join('/');if(!found.delete(k))throw Error('unknown fiber '+k);
  if(JSON.stringify(solve(rec.abc))!==JSON.stringify(rec))throw Error('full norm fibers '+k);
  distribution[rec.marks.length]=(distribution[rec.marks.length]||0)+1;total+=rec.marks.length;
 }
 if(byShape.size||found.size||data.firstProductCap!==40000||data.sources.length!==12||integerPairs!==4384506||incidences!==70||total!==83||distribution[1]!==23||distribution[5]!==12)throw Error('incomplete enumeration');
 return {integerPairs,incidences,charts:data.fibers.length,total,distribution};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const path=fileURLToPath(new URL('./fixed-j-marked-factor.json',import.meta.url));
 console.log(JSON.stringify(verifyMarkedBound(JSON.parse(readFileSync(path,'utf8')))));
}
