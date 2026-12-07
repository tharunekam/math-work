import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import './verify_integer_representatives.mjs';

function checkTriangles(points,choices,nb,p=39,q=2000){
 const n=nb.length,N=points.length,cap=28,edgeIdx=(i,j)=>(j*(j-1)/2+i)*cap,links=new Uint32Array(N*(N-1)/2*cap),S=points.map(v=>v.reduce((a,b)=>a+b,0)),half=(v,z)=>{
 const mask=Math.floor(z/(n+1)),k=z%(n+1),isFull=(mask>>k)&1;if(!Number.isSafeInteger(z)||z<0||mask>=2**n||k<n&&isFull)throw Error('invalid physical code');const y=v.map((x,i)=>2*x*(mask>>i&1)),s=v.reduce((a,b)=>a+b,0);
 if(k<n)y[k]=s-y.reduce((a,b)=>a+b,0);if(y.some((x,i)=>!Number.isSafeInteger(x)||x<0||x>2*v[i])||y.reduce((a,b)=>a+b,0)!==s)throw Error('infeasible physical endpoint');return y;};
 const H=points.map((v,i)=>{const C=choices[i];if(!C?.length||C.length>cap||new Set(C).size!==C.length)throw Error('bad options');return C.map(z=>{const y=half(v,z),d=nb.map(m=>y.reduce((s,t,k)=>s+t*(m>>k&1),0)),e=y.reduce((s,t,k)=>s+t*d[k],0);if(!Number.isSafeInteger(q*e)||q*e>8*p*S[i]*S[i])throw Error('bad diagonal');return {y,d};});});
 let edges=0,emptyPairs=[],miss=[],verified=0,checksum=2166136261;const bit=m=>31-Math.clz32(m&-m);
 for(let j=1;j<N;j++)for(let i=0;i<j;i++){const start=edgeIdx(i,j),lim=8*p*S[i]*S[j];if(!Number.isSafeInteger(q*S[i]*S[j])||!Number.isSafeInteger(lim))throw Error('unsafe integer mixed test');let ct=0;
   for(let a=0;a<H[i].length;a++){const y=H[i][a].y;let m=0;for(let b=0;b<H[j].length;b++){let z=0;const d=H[j][b].d;for(let r=0;r<n;r++)z+=y[r]*d[r];if(q*z<=lim){m|=1<<b;ct++;}}links[start+a]=m;}
   edges+=ct;if(!ct)emptyPairs.push([i,j]);}
 for(let k=2;k<N;k++)for(let j=1;j<k;j++){const jk=edgeIdx(j,k);for(let i=0;i<j;i++){const ij=edgeIdx(i,j),ik=edgeIdx(i,k);let t=-1;
   outer:for(let a=0;a<H[i].length;a++){let m=links[ij+a],h=links[ik+a];if(!h)continue;
     for(;m;m&=m-1){let b=bit(m),z=h&links[jk+b];if(z){t=a*1024+b*32+bit(z);break outer;}}}
   if(t<0)miss.push([i,j,k]);else{verified++;checksum=Math.imul(checksum^t,16777619)>>>0;}}}
 return {vertices:N,options:H.reduce((s,c)=>s+c.length,0),compatiblePairs:edges,emptyPairs,verified,miss,checksum};
}

function ternaryCopositive(z){
 const [x,y,w,a,b,c]=z,zero=typeof x==='bigint'?0n:0,two=typeof x==='bigint'?2n:2;
 if(x<zero||y<zero||w<zero||(a<zero&&a*a>x*y)||(b<zero&&b*b>x*w)||(c<zero&&c*c>y*w))return false;
 const A=x-two*b+w,B=a-b-c+w,C=y-two*c+w,D=b-w,E=c-w,det=A*C-B*B;
 if(A<=zero||det<=zero)return true;
 const s=B*E-C*D,t=B*D-A*E;if(s<=zero||t<=zero||s+t>=det)return true;
 return w*det+D*s+E*t>=zero;
}

export function verifyAdditional(points,nb,expected,proofs,p=39,q=2000){
 const n=nb.length,required=new Set(expected.map(z=>z.join(','))),seen=new Set(),sum=v=>v.reduce((s,x)=>s+x,0n),gcd=(a,b)=>b?gcd(b,a%b):a;
 const stats={triangles:0,leaves:0,bisections:0,maxDepth:0,lotteries:0,ternaryLeavesWithNegativeCross:0,physicalTerms:0};
 const ck=(ok,s)=>{if(!ok)throw Error(s);};const edges=nb.map(m=>Array.from({length:n},(_,j)=>BigInt(m>>j&1)));
 function half(v,c){ck(Number.isSafeInteger(c)&&c>=0,'bad code');const m=Math.floor(c/(n+1)),k=c%(n+1);ck(m<2**n&&!(m>>k&1),'bad vertex mask');const y=v.map((x,j)=>2n*x*BigInt(m>>j&1)),S=sum(v);if(k<n)y[k]=S-sum(y);ck(sum(y)===S&&y.every((t,j)=>t>=0n&&t<=2n*v[j]),'bad physical half');return y;}
 function visit(V,r,d){stats.maxDepth=Math.max(stats.maxDepth,d);if(r.cut){const [i,j]=r.cut;ck(r.cut.length===2&&i!==j&&[i,j].every(z=>Number.isInteger(z)&&z>=0&&z<3),'bad split');
   const a=V[i],b=V[j],u=sum(a),v=sum(b),mid=a.map((x,k)=>x*v+b[k]*u),g=mid.reduce(gcd,0n),M=mid.map(x=>x/g),L=V.slice(),R=V.slice();L[i]=M;R[j]=M;stats.bisections++;visit(L,r.left,d+1);visit(R,r.right,d+1);return;}
   const terms=r.codes?[[1,...r.codes]]:r.terms;ck(Array.isArray(terms)&&terms.length,'missing physical lottery');const S=V.map(sum),Q=Array.from({length:3},()=>[0n,0n,0n]);
   for(const t of terms){ck(t.length===4&&Number.isSafeInteger(t[0])&&t[0]>0,'bad policy mass');const w=BigInt(t[0]),Y=V.map((v,i)=>half(v,t[i+1])),D=Y.map(y=>edges.map(row=>sum(row.map((b,k)=>b*y[k]))));for(let i=0;i<3;i++)for(let j=0;j<3;j++)Q[i][j]+=w*(8n*BigInt(p)*S[i]*S[j]-BigInt(q)*sum(Y[i].map((x,k)=>x*D[j][k])));}
   ck(Q.every((r,i)=>r.every((x,j)=>x===Q[j][i])),'asymmetric physical matrix');const co=[Q[0][0],Q[1][1],Q[2][2],Q[0][1],Q[0][2],Q[1][2]];ck(ternaryCopositive(co),'negative physical triangle');stats.physicalTerms+=terms.length;stats.leaves++;if(terms.length>1)stats.lotteries++;if(co.slice(3).some(x=>x<0n))stats.ternaryLeavesWithNegativeCross++;}
 for(const {tri,tree} of proofs){const key=tri.join(',');ck(required.has(key)&&!seen.has(key),'unexpected or duplicate triangle');seen.add(key);visit(tri.map(i=>points[i].map(BigInt)),tree,0);stats.triangles++;}
 ck(seen.size===required.size,'unfilled original triangles');return stats;
}

export function verifyCenterBounds(P,C,nb){const n=nb.length,sum=a=>a.reduce((s,x)=>s+x,0n);let M=0n,N=1n,at=-1;
 for(let i=0;i<P.length;i++){const v=P[i].map(BigInt),S=sum(v),code=C[i][0],m=Math.floor(code/(n+1)),j=code%(n+1),y=v.map((x,k)=>2n*x*BigInt(m>>k&1));if(j<n)y[j]=S-sum(y);const e=sum(y.map((x,k)=>x*sum(y.map((z,r)=>z*BigInt(nb[k]>>r&1))))),d=8n*S*S;if(e*N>M*d){M=e;N=d;at=i;}}
 if(20164n*M!==361n*N||at!==65)throw Error('center bound');for(const [a,b,D] of [[39n,2000n,641n],[361n,20164n,153n]])if(50n*(4n*D*(D-2n)*(5n*D*a+2n*b)+5n*(D+2n)*b)>20n*D*D*(D+2n)*b)throw Error('radius bound');return true;}

if(process.argv[1]===fileURLToPath(import.meta.url)){
 const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8')),P=read('integer-representatives.json').map(x=>x.w),sites=read('price-forest.json').sites,A=physicalAdj(),nb=sites.map(i=>sites.reduce((m,j,k)=>m|((A[i]>>j&1)<<k),0)),small=read('triangle-shortlist.json'),R=checkTriangles(P,small,nb),proofs=read('triangle-supplements.json');
 verifyCenterBounds(P,small,nb);if(R.emptyPairs.length)throw Error('uncovered physical segment');const supplement=verifyAdditional(P,nb,R.miss,proofs),stats={vertices:R.vertices,options:R.options,compatiblePairs:R.compatiblePairs,segments:R.vertices*(R.vertices-1)/2,first:R.verified,checksum:R.checksum,total:R.verified+R.miss.length,supplement};
 if(JSON.stringify(stats)!==JSON.stringify(read('triangle-receipt.json')))throw Error('receipt mismatch');console.log(JSON.stringify(stats,null,2));
}
