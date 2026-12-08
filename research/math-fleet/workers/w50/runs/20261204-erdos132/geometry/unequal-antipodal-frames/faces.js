'use strict';
const X=require('./arrangement.js'),M=require('./metric.js'),G=require('../centered-square/affine-words.js'),A=require('./words.js'),F=require('../centered-square/full-seed.js'),B=require('../four-six-ruler/observer-bank.js'),D=require('../four-six-ruler/double-seed-projection.js'),R=require('../four-six-ruler/double-real.js'),V=require('../centered-rectangle/rank-three.js'),Q=require('../four-six-ruler/low-intersections.js'),E=require('../four-six-ruler/real-field.js'),K=require('../centered-rectangle/radial-fields.js');
const {add,sub,sc,mul}=F,possible=p=>p.length>1||p[0]>0n,plain=p=>p.every(c=>!c),zero=I=>I[0]<=0n&&I[1]>=0n;
function cluster(Z,ws,eq){const tests=new Map(),sites=[],radii=Array(8).fill(0);function keep(p){const q=B.P.primitiveZ(p);if(q.length>1)tests.set(q.join(),q);}
 if(!M.possible(Z,eq,possible))return {tests,hit:false};
 for(const w of ws){const r=Z.L[w.r],m=add(r,[Z.D]),n=add(r,Z.T),target=sc(mul(r,Z.H),4n*Z.D);for(const i of new Set(w.p[0]))for(const j of new Set(w.p[1])){
  const X=sub(m,Z.L[i]),Y=sub(n,Z.L[j]);if(eq(sub(sc(Y,Z.D),mul(Z.C,X)))||eq(sub(mul(Z.T,X),mul(Z.C,Y))))continue;const test=sub(Z.metric(X,Y),target);if(!eq(test)){keep(test);continue;}sites.push({r:w.r,X,Y});radii[w.r]++;}}
 if(radii.reduce((a,x,i)=>a+Math.min(x,i<2?2:4),0)<12)return {tests,hit:false};
 const adj=[];for(let i=0;i<sites.length;i++){const a=sites[i];adj[i]=[];for(let j=0;j<i;j++){const b=sites[j],p=Z.metric(sub(a.X,b.X),sub(a.Y,b.Y)),ds=Z.L.map(l=>sub(p,sc(mul(l,Z.H),4n*Z.D)));adj[i][j]=ds.some(eq);if(!adj[i][j])for(const p of ds)keep(p);}}
 const count=Array(8).fill(0);function visit(ids,n){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const a=ids[j],r=sites[a].r;if(count[r]>=(r<2?2:4))continue;count[r]++;const hit=visit(ids.slice(j+1).filter(k=>adj[k][a]),n+1);count[r]--;if(hit)return true;}return false;}
 return {tests,hit:visit(sites.map((_,i)=>i),0)};}
function buildZ(z){const encode=z.s.free.length===2?V.encode:p=>B.P.nztrim(p.slice());return M.form(z.L.map(encode),z.s.D,encode(z.s.forms[0]),encode(z.s.forms[1]));}
function solve(z,ws,bank,st,hits){return classifyFace(buildZ(z),z.s.free.length,ws,bank,st,hits,cluster,M.grade);}
function classifyFace(Z,dim,ws,bank,st,hits,component,at,necessary=null){if(dim>2)throw Error('unresolved three-dimensional spoke section');const origin=component(Z,ws,plain,possible);if(origin.hit)hits.push({kind:'flat'});if(!dim)return;const done=new Set();
 for(const h of origin.tests.values()){if(dim===1){if(necessary&&!necessary(h))continue;for(const t of bank.roots(h)){st.univariate++;const f=K.field(t,bank);if(at(Z,f.eq,f.pos).hit)hits.push({kind:'scalar',p:t.p.map(String),I:t.I.map(String)});}continue;}onCurve(h);}
 function onCurve(h){const key=h.join();if(done.has(key))return;done.add(key);const memo=new Map();function ident(p){if(!p.length)return true;if(p.length===1)return false;const id=p.join();if(memo.has(id))return memo.get(id);const g=D.gcd(h,p);if(g.length>1&&g.join()!==key){const e=Error('split curve');e.factor=g;throw e;}const b=g.length>1;memo.set(id,b);return b;}
  try{const t=component(Z,ws,ident,possible);if(t.hit)hits.push({kind:'curve',p:B.decode(h).map(a=>a.map(String))});st.curves++;
   for(const q of t.tests.values()){const u=Q.res(B.decode(h),B.decode(q)),v=Q.res(B.decode(D.swap(h)),B.decode(D.swap(q)));if(!u.length||!v.length)continue;
    for(const a of bank.roots(u))for(const b of bank.roots(v)){st.products++;if(!zero(R.at(h,a.I,b.I))||!zero(R.at(q,a.I,b.I)))continue;st.pairs++;const f=E.evaluator(a,b),pos=p=>R.at(p,a.I,b.I)[1]>0n;if(at(Z,f,pos).hit)hits.push({kind:'point',a:a.p.map(String),b:b.p.map(String),x:a.I.map(String),y:b.I.map(String)});}}
  }catch(e){if(!e.factor)throw e;onCurve(e.factor);onCurve(B.P.primitiveZ(B.P.divZ(h,e.factor)));}}}
function replay(start,end,onlyWeak=false){const bank=R.realBank(),st={charts:0,curves:0,products:0,pairs:0,univariate:0},hits=[];
 if(onlyWeak){const T=require('./rank-one.js').build();for(const [i,z] of T.rows.entries())if(start<=i&&i<end){st.charts++;const h=[];solve(z,z.w,bank,st,h);if(h.length)hits.push({i,h});}return {start,end:Math.min(end,T.rows.length),st,hits,weak:T.wide};}
 const {out}=A.first();for(let i=start;i<Math.min(end,out.length);i++){if(out[i].l.length!==2)continue;const c=X.chart(out[i]),w=X.words(c.flat);if(w.cap<12)continue;st.charts++;const h=[];solve(c.z,w.out,bank,st,h);if(h.length)hits.push({i,h});}
 return {start,end:Math.min(end,out.length),st,hits};}
module.exports={cluster,buildZ,classifyFace,solve,replay};if(require.main===module)console.log(JSON.stringify(replay(+process.argv[2],+process.argv[3],process.argv[4]==='weak')));
