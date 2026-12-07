import {readFileSync} from 'node:fs';
import {A} from './verify_signature_maps.mjs';
import {negativePartPSD} from '../../minimal-capacity-triangles/quadratic_minorant.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8')),data=read('symmetric-cells.json'),ck=(v,s)=>{if(!v)throw Error(s);};
const pop=m=>{let r=0;for(;m;m&=m-1)r++;return r;},groups=[31,992,31<<11,1<<10],ind=[];
for(let m=1;m<65536;m++){let nb=0;for(let i=0;i<16;i++)if(m>>i&1)nb|=A[i];if(!(m&nb)&&(m|nb)===65535)ind.push(m);}
const patterns=[...new Set(ind.map(m=>groups.map(g=>pop(g&m)).join(',')))].map(s=>s.split(',').map(Number));
const rows=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j))).concat(patterns.map(s=>s.map((x,j)=>2-(j===3?5:1)*x)));
const det=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),points=new Set(),dot=(u,v)=>u.reduce((s,x,k)=>s+x*v[k],0);
for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
 let x=[0,1,2,3].map(t=>(t%2?-1:1)*det(...[i,j,k].map(h=>rows[h].filter((_,z)=>z!==t))));if(x.every(v=>!v))continue;if(x.reduce((a,b)=>a+b)<0)x=x.map(t=>-t);if(rows.some(r=>dot(r,x)<0))continue;const g=x.reduce(gcd,0);points.add(x.map(v=>v/g).join(','));}
const P=data.vertices;ck(P.length===6&&points.size===6&&P.every(v=>points.has(v.join(',')))&&new Set(P.map(v=>v.join(','))).size===6,'incorrect extreme capacities');
const facetsOn=(F,apex)=>{const z=rows.map(r=>F.filter(i=>dot(r,P[i])===0)).filter(a=>a.length&&a.length<F.length),sets=[...new Set(z.map(a=>a.join(',')))].map(s=>s.split(',').map(Number));
return sets.filter(s=>!s.includes(apex)&&!sets.some(t=>t.length>s.length&&s.every(i=>t.includes(i)))).map(q=>q.join(',')).sort();};
ck(facetsOn([0,1,2,3,4,5],0).join(';')===['1,2,4,5','3,4,5'].sort().join(';')&&facetsOn([1,2,4,5],5).join(';')===['1,2','2,4'].join(';'),'incorrect pulling dissection');
const roots=[[0,1,2,5],[0,2,4,5],[0,3,4,5]],W=P.map(([a,b,h,z])=>[...Array(5).fill(a),...Array(5).fill(b),5*z,...Array(5).fill(h)].map(BigInt)),sum=v=>v.reduce((s,x)=>s+x,0n),g=(a,b)=>b?g(b,a%b):a;
const stats={maximalIndependentSets:ind.length,aggregatedPatterns:patterns.length,vertices:points.size,rootTetrahedra:3,leaves:0,bisections:0,terms:0,polarizations:0,psdLeaves:0,maxDepth:0};
function visit(V,t,depth){stats.maxDepth=Math.max(stats.maxDepth,depth);if(t.split){const [i,j]=t.split;ck(t.split.length===2&&[i,j].every(x=>Number.isInteger(x)&&x>=0&&x<4)&&i!==j,'bad bisection');
 const a=V[i],b=V[j],S=sum(a),T=sum(b),v=a.map((x,k)=>x*T+b[k]*S),d=v.reduce(g,0n),m=v.map(x=>x/d),L=V.slice(),R=V.slice();L[i]=m;R[j]=m;stats.bisections++;visit(L,t.left,depth+1);visit(R,t.right,depth+1);return;}
 const S=V.map(sum),Q=V.map(()=>V.map(()=>0n));ck(t.terms?.length,'missing portfolio');for(const [w,...codes] of t.terms){ck(Number.isSafeInteger(w)&&w>0&&codes.length===4,'bad policy');const Y=codes.map((z,i)=>{ck(Number.isSafeInteger(z)&&z>=0,'invalid selector');const h=Math.floor(z/17),k=z%17;ck(h<65536&&!(h>>k&1),'bad occupancy code');const y=V[i].map((x,j)=>2n*x*BigInt(h>>j&1));if(k<16)y[k]=S[i]-sum(y);ck(y.every((x,j)=>x>=0n&&x<=2n*V[i][j])&&sum(y)===S[i],'false physical half');return y;});
 const D=Y.map(y=>A.map(m=>sum(y.map((v,k)=>v*BigInt(m>>k&1)))));for(let i=0;i<4;i++)for(let j=0;j<4;j++)Q[i][j]+=BigInt(w)*(4n*S[i]*S[j]-25n*sum(Y[i].map((x,k)=>x*D[j][k])));}
 ck(Q.every((r,i)=>r.every((x,j)=>x===Q[j][i])),'asymmetric cost');if(t.psd){ck(negativePartPSD(Q),'negative PSD minorant');stats.psdLeaves++;}else ck(Q.every(r=>r.every(x=>x>=0n)),'negative polarized bound');
 stats.terms+=t.terms.length;stats.leaves++;stats.polarizations+=10;}
ck(data.cells.length===3,'missing tetrahedron');for(let i=0;i<3;i++){const x=data.cells[i];ck(x.I.join()===roots[i].join(),'wrong simplex');visit(x.I.map(i=>W[i]),x.tree,0);}
console.log(JSON.stringify(stats));