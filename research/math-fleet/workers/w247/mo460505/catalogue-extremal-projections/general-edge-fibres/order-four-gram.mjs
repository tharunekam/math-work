import assert from 'node:assert/strict';
import {frameAlgebra,centralPartitions,supportOrbits} from './projected-order-three.mjs';
import {published,skeleton} from '../edge-fibres/skeleton.mjs';

function fourCase(C,pent){
 const E=C.edges,g=C.gen,next=E.map(e=>E.indexOf([g[+e[0]],g[+e[1]]].sort((a,b)=>a-b).join(''))),layers=[],pop=new Uint8Array(32768);
 for(let i=1;i<32768;i++)pop[i]=pop[i>>1]+(i&1);for(let e=0;e<15;e++)if(!layers.some(L=>L.includes(e))){const L=[];let x=e;do{L.push(x);x=next[x];}while(x!==e);layers.push(L);}
 layers.sort((a,b)=>a.length-b.length||a[0]-b[0]);const len=layers.map(q=>q.length),L=layers.length;
 const mask=row=>row.reduce((m,k)=>m|1<<k,0),P=pent.map(r=>mask(r.e)),freq=(x,y)=>4-pent.filter(r=>r.e.includes(x)&&r.e.includes(y)).length;
 const req=C.reps.map(([x,y])=>freq(x,y)),M=[];for(let i=0;i<L;i++){M.push(8*len[i]);for(let j=0;j<=i;j++){let n=0;for(const e of layers[i])for(const h of layers[j])if(i!==j||e<h)n+=freq(e,h);M.push(n);}}
 const all=C.orbits.map(o=>{const S=o.rows.map(mask),v=layers.map(L=>L.filter(x=>o.rows[0].includes(x)).length),n=o.rows.length,w=[];
 for(let i=0;i<L;i++){w.push(n*v[i]);for(let j=0;j<=i;j++)w.push(n*(i===j?v[i]*(v[i]-1)/2:v[i]*v[j]));}
 return {...o,code:BigInt(o.code),S,v,n,w};}).filter(o=>o.S.every((m,i)=>P.every(p=>pop[m&p]<=4)&&o.S.slice(0,i).every(p=>pop[m&p]<=4))&&o.freq.every((v,i)=>v<=req[i]));
 const short=all.filter(x=>x.n<4),full=all.filter(x=>x.n===4),sel=[],rest=req.slice(),moment=M.slice(),summary={},matrices=[];
 function finish(k){if(moment.some(v=>v<0||v%4))return;const A=[],B=[],D=Array.from({length:L},()=>Array(L).fill(0));let t=0;
 for(let c=0;c<L;c++){A.push(moment[t++]/4);for(let j=0;j<=c;j++){const u=moment[t++]/4;if(c===j)B.push(u);else D[c][j]=D[j][c]=u;}}
 const profiles=len.map((max,col)=>{const out=[];function build(rem,lo,sum,sq,row){if(!rem){if(!sum&&!sq)out.push(row);return;}for(let i=lo;i<=max;i++){const h=i*(i-1)/2;if(sum>=i&&sq>=h)build(rem-1,i,sum-i,sq-h,row.concat(i));}}build(k,0,A[col],B[col],[]);return out;});
 if(profiles.some(p=>!p.length))return;summary[k]=(summary[k]||0)+1;
  const gram=D.map((r,i)=>r.map((v,j)=>i===j?A[i]+2*B[i]:v));
  const det=M=>M.length?M[0].reduce((s,n,i)=>s+(i%2?-1:1)*n*det(M.slice(1).map(r=>r.filter((_,j)=>i!==j))),0):1;
  matrices.push({short:sel.map(o=>o.m),k,gram,det:det(gram)});
 }
 let shortNodes=0;
 function choose(i,weight){shortNodes++;if(weight%4===0)finish((20-weight)/4);
 if(weight>=20)return;for(let j=i;j<short.length;j++){const u=short[j];if(weight+u.n>20||u.freq.some((x,k)=>x>rest[k])||sel.some(o=>u.S.some(m=>o.S.some(z=>pop[m&z]>4))))continue;
 for(let k=0;k<rest.length;k++)rest[k]-=u.freq[k];for(let k=0;k<M.length;k++)moment[k]-=u.w[k];sel.push(u);choose(j+1,weight+u.n);sel.pop();
 for(let k=0;k<M.length;k++)moment[k]+=u.w[k];for(let k=0;k<rest.length;k++)rest[k]+=u.freq[k];}}
 choose(0,0);return {summary,matrices,shortNodes,layers,fullRows:full.length,shortRows:short.length};
}
const V=[0,1,2,3,4,5],perm=q=>q.length?q.flatMap(x=>perm(q.filter(y=>x!==y)).map(p=>[x,...p])):[[]],S=perm(V),A=frameAlgebra(S);
function make(g){const H=A.group([A.index.get(g.join(''))]),P=centralPartitions(S,H),O=supportOrbits(P.edges,H,S);
const normal=S.map((_,i)=>i).filter(i=>H.every(h=>H.includes(A.mul[A.mul[A.inv[i]][h]][i]))), seen=new Set, representatives=[];
const key=p=>p.map(q=>q.f+'/'+q.e.slice().sort((a,b)=>a-b).join(',')).sort().join(';');for(const [i,p] of P.rows.entries()){if(seen.has(key(p)))continue;representatives.push(i);
for(const n of normal){const v=S[n],e=P.edges.map(t=>P.edges.indexOf([v[+t[0]],v[+t[1]]].sort((a,b)=>a-b).join('')));seen.add(key(p.map(q=>({f:v[q.f],e:q.e.map(b=>e[b])}))));}}
return {C:{...O,gen:g,edges:P.edges},P,representatives};}
const out=[];
for(const g of [[1,2,3,0,4,5],[1,2,3,0,5,4]]){const {C,P,representatives}=make(g);
for(const i of representatives){const r=fourCase(C,P.rows[i]),dets={};for(const m of r.matrices){assert.equal(m.k,4);assert(m.det!==0);dets[m.det]=(dets[m.det]||0)+1;}
out.push({g,index:i,shortNodes:r.shortNodes,possible:r.matrices.length,dets});}}
assert.deepEqual(out.map(s=>s.possible),[0,0,0,17,0]);
const s=skeleton(published().blocks),pent=s.rows.filter(r=>r.f>=0).map(r=>({f:r.f-60,e:r.edges})),nets=s.rows.filter(r=>r.f<0).map(r=>r.edges),actual=new Set(nets.map(r=>r.join(',')));
const g=s.perms.find(h=>A.group([A.index.get(h.v.join(''))]).length===4).v;
const {C}=make(g),r=fourCase(C,pent),orbits=C.orbits.filter(o=>o.rows.every(b=>actual.has(b.join(',')))),f=orbits.filter(q=>q.rows.length===4),ks=orbits.filter(o=>o.rows.length<4).map(o=>o.m).sort((a,b)=>a-b).join('/');
const gram=r.layers.map(I=>r.layers.map(J=>f.reduce((v,o)=>v+I.filter(e=>o.rows[0].includes(e)).length*J.filter(e=>o.rows[0].includes(e)).length,0)));
const test=r.matrices.find(m=>m.short.slice().sort((a,b)=>a-b).join('/')===ks);
assert(test);assert.deepEqual(test.gram,gram);assert.equal(test.det,0);
console.log(JSON.stringify({out,positive:{g,shortKey:ks,k:f.length,gram,det:test.det}}));
