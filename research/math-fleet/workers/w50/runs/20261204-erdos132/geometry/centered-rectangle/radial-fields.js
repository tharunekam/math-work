'use strict';
const A=require('./word-classes.js'),F=require('../centered-square/full-seed.js'),B=require('../four-six-ruler/observer-bank.js'),R=require('../four-six-ruler/double-real.js'),I=require('../six-higher-model-nine-real-census.js');
const {add,sub,mul,sc,sq}=F,{gcdZ,divZ,primitiveZ}=B.P,over=I.over,zero=u=>u[0]<=0n&&u[1]>=0n;
function context(D,C,hex){const a=(hex?2n:1n)*D,H=sub([a*a],sq(C));return {D,C,a,H,
 metric:(X,Y,s=1)=>sub(sc(add(sq(X),sq(Y)),a*a),sc(mul(C,mul(X,Y)),2n*a*BigInt(s)))};}
function norms(z,w){const {L,M}=z,[[a,b],[c,d]]=w.p,X=sub(L[a],L[b]),Y=sub(L[c],L[d]),right=sc(mul(L[w.r],M.H),16n*M.D);
 return [...new Map([1,-1].map(s=>{const p=sub(M.metric(X,Y,s),right);return [p.join(),p];})).values()];}
function grade(L,M,eq,pos){
 const {D,C,a,H}=M;if(!pos(C)||!pos(sub([a],C))||eq(C)||eq(sub([a],C))||L.some(p=>!pos(p)||eq(p))||L.some((p,i)=>L.slice(0,i).some(q=>eq(sub(p,q)))))return {valid:false,n:0,hit:false};
 const sites=[],count=L.map(()=>0),has=p=>L.some(v=>eq(sub(p,v)));
 for(let r=0;r<L.length;r++){if(eq(sub(L[r],[D])))continue;const m=add(L[r],[D]),target=sc(mul(L[r],H),4n*D),axis=[];
  for(const l of L){const X=sub(m,l);if(has(add(m,X)))axis.push(X);}
  for(const X of axis)for(const Y of axis){if(eq(sub(sc(Y,a),mul(C,X)))||eq(sub(sc(X,a),mul(C,Y)))||!eq(sub(M.metric(X,Y),target)))continue;
   sites.push({r,X,Y});count[r]++;}}
 if(count.reduce((n,v)=>n+Math.min(v,4),0)<12)return {valid:true,n:sites.length,hit:false};
 const adj=sites.map(()=>[]),target=L.map(k=>sc(mul(k,H),4n*D));for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){
  const f=sites[i],g=sites[j],v=M.metric(sub(f.X,g.X),sub(f.Y,g.Y));adj[i][j]=target.some(k=>eq(sub(v,k)));}
 function visit(ids,n,v){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const k=ids[j],r=sites[k].r;if(v[r]>=4)continue;v[r]++;const hit=visit(ids.slice(j+1).filter(w=>adj[w][k]),n+1,v);v[r]--;if(hit)return true;}return false;}
 return {valid:true,n:sites.length,hit:visit(sites.map((_,i)=>i),0,Array(L.length).fill(0))};
}
function field(root,bank){
 const val=p=>p.reduceRight((v,a)=>I.plus(I.times(v,root.I),I.int(a)),I.int(0)),seen=new Map();
 function eq(p){if(!p.length)return true;if(!zero(val(p)))return false;const k=p.join();if(!seen.has(k)){const g=gcdZ(p,root.p),list=bank.roots(g);seen.set(k,list.some(q=>over(q.I,root.I)&&root.all.filter(v=>over(v.I,q.I)).length===1));}return seen.get(k);}
 return {eq,pos:p=>val(p)[1]>0n};
}
function forms(z,hex,encode=p=>B.P.nztrim(p.slice())){const L=z.L.map(encode),C=hex?[z.s.D]:encode(z.s.forms[0]);return {L,M:context(z.s.D,C,hex)};}
function one(z,hex,bank){
 const f=forms(z,hex),a=norms(f,z.a),b=norms(f,z.b),ps=new Map();let wild=false;
 for(const p of a)for(const q of b){if(!p.length&&!q.length){wild=true;continue;}const h=gcdZ(p,q);if(h.length>1)ps.set(h.join(),h);}
 const hits=[];let real=0,valid=0,max=0;for(const p of ps.values())for(const t of bank.roots(p)){real++;const K=field(t,bank),g=grade(f.L,f.M,K.eq,K.pos);if(g.valid)valid++;max=Math.max(max,g.n);if(g.hit)hits.push({p:t.p.map(String),I:t.I.map(String)});}
 return {wild,real,valid,max,hits};
}
function run(hex=false){const a=A.setup(hex),bank=R.realBank(),stats={rank4:0,real:0,valid:0,max:0},wild=[],rank3=[],rank2=[],hits=[];
 for(const [i,z]of a.pairs.entries()){if(z.l.length<4){(z.l.length===3?rank3:rank2).push(i);continue;}stats.rank4++;
  const g=one(z,hex,bank);stats.real+=g.real;stats.valid+=g.valid;stats.max=Math.max(stats.max,g.max);if(g.wild)wild.push(i);if(g.hits.length)hits.push({i,hits:g.hits});}
 return {hex,pairs:a.pairs.length,stats,wild,rank3,rank2,hits};
}
module.exports={context,norms,grade,field,forms,one,run};