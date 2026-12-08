'use strict';
const A=require('./word-classes.js'), G=require('../centered-square/affine-words.js'), R=require('./radial-fields.js'), F=require('../centered-square/full-seed.js');
const B=require('../four-six-ruler/observer-bank.js'), D=require('../four-six-ruler/double-seed-projection.js'), Z=require('../four-six-ruler/double-real.js'), E=require('../four-six-ruler/real-field.js'), M=require('../four-six-ruler/low-intersections.js');
const P=B.P, fs=require('fs'), nkey=p=>p.join(), wordKey=w=>w.r+'|'+w.p.map(nkey).join('/');
function encode(p){const stride=[0,1,8,64],o=[];for(let i=0;i<p.length;i++)if(p[i]){while(o.length<=stride[i])o.push(0n);o[stride[i]]=p[i];}return o;}
function feasible(z,words){const v=R.forms(z,true,encode);return words.every(w=>R.norms(v,w).some(p=>p.length!==1));}
function scalar(z,ws,bank){const o=R.forms(z,true),rows=ws.map(w=>R.norms(o,w));let supports=[[]];
 for(const opts of rows){const next=new Map();for(const p of supports)for(const q of opts){const h=P.gcdZ(p,q);if(h.length!==1)next.set(nkey(h),h);}supports=[...next.values()];}
 let wild=supports.some(p=>!p.length),real=0,valid=0,max=0;const hits=[];
 if(!z.s.free.length&&wild){const q=R.grade(o.L,o.M,p=>!P.nztrim(p.slice()).length,p=>p[0]>0n);if(q.valid)valid++;if(q.hit)hits.push(['fixed']);max=q.n;wild=false;}
 for(const p of supports)if(p.length>1)for(const t of bank.roots(p)){real++;const K=R.field(t,bank),q=R.grade(o.L,o.M,K.eq,K.pos);if(q.valid)valid++;max=Math.max(max,q.n);if(q.hit)hits.push(t.I.map(String));}
 return {wild,real,valid,max,hits};}
function roots2(z,ws,bank){
 const f=R.forms(z,true,([c,a,b])=>D.pack([[c,a],[b]].map(P.nztrim))),H=[...f.L];for(let i=0;i<f.L.length;i++)for(let j=0;j<i;j++)H.push(F.sub(f.L[i],f.L[j]));
 function stripped(p){for(const h of H){if(p.length<2)break;p=D.strip(p,h);}return p;}
 const norms=ws.map(w=>R.norms(f,w).map(stripped)),curves=new Map(),points=new Map();let wild=false;
 function visit(j,list){if(j<norms.length){for(const p of norms[j])if(p.length!==1)visit(j+1,p.length?[...list,p]:list);return;}
  if(!list.length){wild=true;return;}const p=list[0],g=list.reduce((a,b)=>D.gcd(a,b));if(g.length>1)curves.set(nkey(g),g);if(list.length===1)return;
  const a=P.divZ(p,g);if(a.length<2)return;let b=[];for(let k=1;k<=12;k++){let q=[];for(const r of list)q=F.add(F.sc(q,k),r);if(q.length&&D.gcd(p,q).join()===g.join()){b=P.divZ(q,g);break;}}
  if(!b.length)throw Error('generic linear combination failed');
  if(b.length<2)return;const u=M.res(B.decode(a),B.decode(b)),v=M.res(B.decode(D.swap(a)),B.decode(D.swap(b)));if(u.length&&v.length)points.set(u.join()+'|'+v.join(),{u,v});}
 visit(0,[]);let boxes=0,valid=0,max=0;const hits=[];for(const {u,v}of points.values())for(const x of bank.roots(u))for(const y of bank.roots(v)){boxes++;const g=R.grade(f.L,f.M,E.evaluator(x,y),p=>Z.at(p,x.I,y.I)[1]>0n);if(g.valid)valid++;max=Math.max(max,g.n);if(g.hit)hits.push([x.I.map(String),y.I.map(String)]);}
 return {wild,curves:[...curves.values()].map(p=>B.decode(p).map(v=>v.map(String))),boxes,valid,max,hits};}
function pairs(){const rows=Array.from({length:8},(_,i)=>require('./hex-r3-'+String(i*1000).padStart(5,'0')+'.json').rows).flat(),four=require('./hex-rank-four.json');
 return [...new Set([...four.rank2,...four.wild,...rows.filter(q=>q.wild||q.curves.length).map(q=>q.i)])].sort((a,b)=>a-b);}
function build(S,index){
 const z=S.pairs[index],base=[z.a,z.b];if(!feasible(z,base))return [];
 const third=[...S.words,...G.types(true)].filter(w=>w.r!==z.a.r&&w.r!==z.b.r&&w.r!==0),ret=[],seen=new Set();
 const group=S.perms.filter(p=>base.every(w=>wordKey(w)===wordKey(require('../centered-square/seed-classes.js').move(w,p))));
 for(const w of require('../centered-square/seed-classes.js').reps(third,group)){const l=G.rref([...z.l.map(p=>p[1]),...G.affine(S.seed,w)]);if(!l)continue;const s=G.section(l),L=S.seed.map(k=>G.pull(k,s));if(L.some(p=>p.every(x=>!x))||new Set(L.map(nkey)).size!==8)continue;
  const q={l,s,L},ws=[...base,w];if(feasible(q,ws))ret.push({q,ws});}
 return ret;}
function batch(S,start,end){
 const a=pairs(),bank=Z.realBank(),wild=[],hits=[],ranks={},stats={real:0,valid:0,boxes:0,max:0};for(const index of a.slice(start,end))for(const {q,ws}of build(S,index)){
  const rank=q.l.length;ranks[rank]=(ranks[rank]||0)+1;let o;if(rank>=4)o=scalar(q,ws,bank);else if(rank===3)o=roots2(q,ws,bank);else o={wild:true};stats.real+=o.real||0;stats.valid+=o.valid||0;stats.boxes+=o.boxes||0;stats.max=Math.max(stats.max,o.max||0);if(o.hits?.length)hits.push({index,w:ws[2],hits:o.hits});if(o.wild||o.curves?.length)wild.push({index,w:ws[2],rank,plane:o.wild,c:o.curves||[]});}
 return {start,end,pairCount:a.length,ranks,stats,wild,hits};}
module.exports={encode,feasible,scalar,roots2,pairs,build,batch};
