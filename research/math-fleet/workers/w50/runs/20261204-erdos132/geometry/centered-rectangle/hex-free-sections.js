'use strict';
const R=require('./radial-fields.js'),F=require('../centered-square/full-seed.js'),Z=require('../four-six-ruler/double-real.js'),P=require('../four-six-ruler/observer-bank.js').P;
const {add,sub,sc,mul}=F;
function line(z,bank){const {L,M}=R.forms(z,true),old=[...new Set(L.map(k=>k.join()))],polys=new Map(),sites=[];
 const put=p=>{p=P.primitiveZ(p);if(p.length>1)polys.set(p.join(),p);};
 function support(options){let ps=[[]];for(const row of options){const next=new Map();for(const p of ps)for(const q of row){let g=P.gcdZ(p,q);if(g.length!==1)next.set(g.join(),g);}ps=[...next.values()];}for(const p of ps)put(p);return ps.some(p=>!p.length);}
 for(let i=0;i<8;i++){const r=L[i];if(!sub(r,[M.D]).length)continue;const m=add(r,[M.D]);for(const a of L)for(const b of L){
  const X=sub(m,a),Y=sub(m,b);if(!sub(sc(Y,M.a),mul(M.C,X)).length||!sub(sc(X,M.a),mul(M.C,Y)).length)continue;
  const pol=sub(M.metric(X,Y),sc(mul(r,M.H),4n*M.D)),left=L.map(k=>sub(add(m,X),k)),right=L.map(k=>sub(add(m,Y),k));
  if(support([[pol],left,right]))sites.push({X,Y,r:i});}}
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const q=M.metric(sub(sites[i].X,sites[j].X),sub(sites[i].Y,sites[j].Y)),c=L.map(v=>sub(q,sc(mul(v,M.H),4n*M.D)));if(c.every(p=>p.length))for(const p of c)put(p);}
 const generic=R.grade(L,M,p=>p.length===0,()=>true);if(generic.hit)throw Error('generic parameter clique');let real=0,valid=0,max=generic.n;const hits=[];
 for(const p of polys.values())for(const root of bank.roots(p)){real++;const K=R.field(root,bank),g=R.grade(L,M,K.eq,K.pos);if(g.valid)valid++;max=Math.max(max,g.n);if(g.hit)hits.push([p.map(String),root.I.map(String)]);}
 return {polynomials:polys.size,generic:generic.n,real,valid,max,hits};}
function freeTwo(z){const D=z.s.D,L=z.L.filter(p=>p.slice(1).every(v=>!v)).map(p=>p[0]),M=R.context(D,[D],true);
 if(L.length!==6||new Set(L.map(String)).size!==6)throw Error('two independent free labels expected');const has=p=>L.includes(p),sites=[],nKnown=L.length;
 if(L.some(t=>t<=0n))return {n:0,hit:false};for(let i=0;i<L.length;i++){const r=L[i];if(r===D)continue;const m=r+D,axis=L.map(a=>m-a).filter(x=>has(m+x));
  for(const X of axis)for(const Y of axis){if(2n*X===Y||2n*Y===X||X*X+Y*Y-X*Y!==3n*D*r)continue;sites.push({i,X,Y});}}
 const edges=sites.map(()=>[]),known=L.map(v=>3n*D*v),target=new Map(known.map((v,i)=>[String(v),i]));for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const x=sites[i].X-sites[j].X,y=sites[i].Y-sites[j].Y,k=String(x*x+y*y-x*y);if(!target.has(k))target.set(k,target.size);edges[i][j]=target.get(k);}
 function walk(sel,ids,n,counts,colors){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const k=ids[j],r=sites[k].i;if(counts[r]>=4)continue;const next=new Set(colors);for(const w of sel){const c=edges[k][w];if(c>=nKnown)next.add(c);}if(next.size>2)continue;counts[r]++;const ok=walk([...sel,k],ids.slice(j+1),n+1,counts,next);counts[r]--;if(ok)return true;}return false;}
 return {n:sites.length,hit:walk([],sites.map((_,i)=>i),0,Array(6).fill(0),new Set())};}
module.exports={line,freeTwo};
