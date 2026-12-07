// Uses the pinned W50 cyclotomic integer library, previously used for the full-norm search.
// Pass the W50 research run directory, conductor, first star index, exclusive final index.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
const p=path.resolve(process.argv[2],'certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs');
const bytes=fs.readFileSync(p);
if(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex')!=='1c9fdbd6c7e2dc4fc325cda3a67630848d242b5d')throw Error('Incorrect cyclotomic integer library');
const {cyclotomic}=await import(pathToFileURL(p).href);
function symbolic(cyclotomic){
 const Q=cyclotomic(60),Z=i=>Q.z(i),one=Q.one,zero=Q.zero;
 const key=(i,j)=>i+','+j,read=k=>k.split(',').map(Number);
 function clean(p){return new Map([...p].filter(([,v])=>!Q.eq(v,zero)));}
 const mon=(i,j,v=one)=>new Map([[key(i,j),v]]),O=new Map(),R=mon(0,0),A=mon(2,0),C=mon(0,2);
 function sum(a,b,k=1){const c=new Map(a);for(const [d,v] of b){const f=c.get(d)||zero;c.set(d,k===1?Q.add(f,v):Q.sub(f,v));}return clean(c);}
 function prod(a,b){const c=new Map();for(const [u,f] of a)for(const [v,g] of b){const [i,j]=read(u),[k,l]=read(v),s=key(i+k,j+l);c.set(s,Q.add(c.get(s)||zero,Q.mul(f,g)));}return clean(c);}
 function conj(a){const c=new Map();for(const [u,f] of a){const [i,j]=read(u);c.set(key(-i,-j),Q.sigma(f,-1));}return c;}
 function reciprocal(a){if(!a.size)return false;const b=conj(a),[e,f]=[...a][0],[i,j]=read(e);
   for(const [d,g] of b){const [k,l]=read(d),p=i-k,q=j-l;
     if([...b].every(([v,h])=>{const [x,y]=read(v),z=a.get(key(x+p,y+q));return z&&Q.eq(Q.mul(h,f),Q.mul(z,g));}))return true;}
   return false;}
 const terms=[[0,0,0],[1,0,0],[-1,0,0],[0,1,0],[0,0,-1],[1,0,-1],[-1,1,0],[0,1,-1]];
 const directions=new Set(['0,0','2,0','0,2','4,0','0,4','1,0','0,1','-2,0','0,-2']);for(const [d,a,c] of terms)for(const [D,A,C] of terms)if(d!==D){const x=-2*(a-A)/(d-D),y=-2*(c-C)/(d-D);if(!Number.isInteger(x)||!Number.isInteger(y))throw Error('denominator');directions.add(key(x,y));}
 function candidates(){const hits=[];for(const d of directions){const [i,j]=read(d);for(let p=0;p<60;p++){
  const z=mon(i,j,Z(p)),E=sum(R,z,-1),P=sum(E,A,-1),Q1=sum(E,C,-1);
  if(!E.size||!P.size||!Q1.size)continue;
  const sp=reciprocal(P),sq=reciprocal(Q1),rot=(!sp&&!sq)&&reciprocal(prod(P,conj(Q1)));
  if(sp||sq||rot)hits.push({i,j,p,sp,sq,rot});
 }}return hits;}
 return {Q,mon,O,R,A,C,sum,prod,conj,reciprocal,candidates};
}
function gadget(X){const {Q,mon,O,R,A,C,sum,prod,conj,reciprocal}=X,U=[R,A,C],choices=U.map((r,i)=>{const c=[];for(let j=0;j<3;j++)if(j!==i)c.push([i+'<-'+j,sum(r,prod(prod(r,r),conj(U[j])),-1)]);for(const a of [-1,1])c.push([i+'*'+a,prod(r,mon(0,0,Q.z(10*a)))]);return c;});let tested=0;const hits=[];for(const a of choices[0])for(const b of choices[1])for(const c of choices[2]){const pts=[O,...U,a[1],b[1],c[1]],outside=[];tested++;let ok=true;for(let i=0;i<pts.length&&ok;i++)for(let j=0;j<i;j++){const w=sum(pts[i],pts[j],-1);if(!w.size)continue;if(reciprocal(w))continue;if(outside.length&&!reciprocal(prod(w,conj(outside[0])))){ok=false;break;}outside.push(w);}if(ok)hits.push([a[0],b[0],c[0],outside.length]);}return {tested,hits};}

const X=symbolic(cyclotomic);
console.log(JSON.stringify({candidates:X.candidates(),gadget:gadget(X)},null,2));
