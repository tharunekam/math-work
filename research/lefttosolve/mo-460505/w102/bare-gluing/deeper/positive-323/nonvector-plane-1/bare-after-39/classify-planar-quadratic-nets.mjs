import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
export function planarQuadraticNets() {
 const p3=[1,3,9,27,81,243],digits=n=>p3.map(p=>Math.floor(n/p)%3),encode=d=>d.reduce((s,x,i)=>s+p3[i]*((x%3+3)%3),0),all=Array.from({length:729},(_,n)=>digits(n));
 const det=v=>v[0]*(v[1]*v[2]-v[5]*v[5])-v[3]*(v[3]*v[2]-v[5]*v[4])+v[4]*(v[3]*v[5]-v[1]*v[4]);
 const ok=all.map(v=>det(v)%3!==0),sum=(x,y)=>encode(all[x].map((v,i)=>v+all[y][i])),neg=x=>encode(all[x].map(v=>-v));
 const add=new Uint16Array(729*729);for(let x=0;x<729;x++)for(let y=0;y<729;y++)add[729*x+y]=sum(x,y);
 const plus=(a,b)=>add[729*a+b],nets=new Map(),pivots=[],count={total:0};
 function enumerate(p){
  if(p.length<3){for(let k=p.length?p[p.length-1]+1:0;k<=6-(3-p.length);k++)enumerate([...p,k]);return;}
  const rows=[Array(6).fill(0),Array(6).fill(0),Array(6).fill(0)],free=[];for(let i=0;i<3;i++){rows[i][p[i]]=1;for(let j=p[i]+1;j<6;j++)if(!p.includes(j))free.push([i,j]);}
  function fill(k){if(k<free.length){const [i,j]=free[k];for(let v=0;v<3;v++){rows[i][j]=v;fill(k+1);}return;}
   count.total++;const basis=rows.map(encode);if(basis.some(x=>!ok[x]))return;
   const vectors=[0];for(const b of basis){const n=vectors.length;for(const v of [b,neg(b)])for(let i=0;i<n;i++){const w=plus(v,vectors[i]);if(!ok[w])return;vectors.push(w);}}
   vectors.sort((a,b)=>a-b);nets.set(vectors.join(','),{basis,vectors});
  }fill(0);
 }
 enumerate([]);
 const V=Array.from({length:27},(_,i)=>digits(i).slice(0,3)),code=v=>v[0]+3*v[1]+9*v[2],GL=[];
 for(let a=1;a<27;a++)for(let b=1;b<27;b++)for(let c=1;c<27;c++){const [u,v,w]=[V[a],V[b],V[c]],delta=u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0]);if(delta%3)GL.push([u,v,w]);}
 const orbitBy=new Map(),orbits=[];
 function transform(basis,g){
  function bi(m,x,y){return m[0]*x[0]*y[0]+m[1]*x[1]*y[1]+m[2]*x[2]*y[2]+m[3]*(x[0]*y[1]+x[1]*y[0])+m[4]*(x[0]*y[2]+x[2]*y[0])+m[5]*(x[1]*y[2]+x[2]*y[1]);}
  const bs=basis.map(k=>{const m=all[k];return encode([bi(m,g[0],g[0]),bi(m,g[1],g[1]),bi(m,g[2],g[2]),bi(m,g[0],g[1]),bi(m,g[0],g[2]),bi(m,g[1],g[2])]);});
  const span=[0];for(const b of bs){const s=span.length;for(const y of [b,neg(b)])for(let i=0;i<s;i++)span.push(plus(span[i],y));}return span.sort((a,b)=>a-b).join(',');
 }
 for(const [id,r]of nets)if(!orbitBy.has(id)){
  const orbit=new Set(GL.map(g=>transform(r.basis,g)));const index=orbits.length;for(const k of orbit){if(!nets.has(k)||orbitBy.has(k))throw Error('Bad quadratic-net orbit');orbitBy.set(k,index);}orbits.push({representative:r.basis,orbit_size:orbit.size,stabilizer:GL.length/orbit.size,example:r.basis.map(n=>all[n])});
 }
 function polynomialClass(power){
  const mul=(x,y)=>{const a=V[x],b=V[y],p=Array(5).fill(0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)p[i+j]+=a[i]*b[j];for(let i=4;i>=3;i--){p[i-2]+=p[i];p[i-3]+=p[i];}return code(p.slice(0,3).map(v=>v%3));},fx=x=>{let v=1;for(let j=0;j<power;j++)v=mul(v,x);return V[v];};
  const unit=[1,3,9],bs=[0,1,2].map(k=>{const [a,b,c]=unit.map(i=>fx(i)[k]);return encode([a,b,c,...[[0,1],[0,2],[1,2]].map(([i,j])=>2*(fx(unit[i]+unit[j])[k]-fx(unit[i])[k]-fx(unit[j])[k]))]);});
  const key=transform(bs,[V[1],V[3],V[9]]);const ix=orbitBy.get(key);return {basis:bs,orbit:ix===undefined?null:ix};
 }
 return {ternary_symmetric_matrix_dimension:6,three_spaces:count.total,nonsingular_nets:nets.size,linear_group_order:GL.length,orbits,classical_square:polynomialClass(2),fourth_power:polynomialClass(4),tenth_power:polynomialClass(10)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [out]=process.argv.slice(2);if(!out)throw Error('Expected OUTPUT');writeFileSync(out,JSON.stringify(planarQuadraticNets(),null,2)+'\n');}
