import {phaseGraph} from '../exact-stars.mjs';
import {split} from './orbit-sieve.mjs';
export function chartPaths(n){
 const G=phaseGraph(n),{w,z,get,plus,minus,key,valid,edges}=G,rows=[],s=n/6,sids=[];
 const sums=new Map([[key(z),[]]]);let newStep=[[z,[]]];function repr(v){const tag=key(v);while(!sums.has(tag)){const following=[];for(const [q,row]of newStep)for(let i=0;i<n;i++){const u=plus(q,w[i]),t=key(u);if(!sums.has(t)){const r=[...row,i];sums.set(t,r);following.push([u,r]);}}newStep=following;if(!newStep.length||newStep[0][1].length>7)throw Error('word too large');}return sums.get(tag);}
 function visit(S,path){if(rows.length>5000||path.length>15)throw Error('path bound');const v=S.at(-1),E=edges(S),candidate=[];
  for(let i=0;i<n;i++){const x=plus(v,w[i]);if(S.some(y=>key(y)===key(x))||!valid([...S,x]))continue;const old=S.slice(0,-1).map((y,j)=>get(minus(x,y)).ray?j:-1).filter(j=>j>=0);if(old.length===0)candidate.push([i,x]);}
  const diffs=S.flatMap((x,i)=>S.slice(0,i).map((y,j)=>({i,j,x:minus(x,y),u:get(minus(x,y))})));
  const ref=S.slice(0,-1).map((y,i)=>{const x=minus(y,v),sq=G.mult(x,G.conj(x));return key(sq)===key(w[0])?null:{i,t:repr(x),len:get(x)};}).filter(Boolean).sort((a,b)=>a.t.length-b.t.length);
  const tilted=diffs.filter(q=>!G.invariant(q.x)).map(q=>({...q,word:repr(q.x)})).sort((a,b)=>a.word.length-b.word.length);
  const dirs=E.at(-1).map(i=>w.findIndex(q=>key(q)===key(minus(S[i],v))));let rule;
  if(tilted.length&&ref.length)rule={refs:[ref[0].t],W:tilted[0].word};
  else if(ref.length>=2)rule={refs:ref.slice(0,2).map(r=>r.t)};
  else throw Error('no local test '+JSON.stringify(path));
  rows.push({path,dirs,rule,candidate:candidate.map(x=>x[0]),extra:E.at(-1).filter(i=>i!==S.length-2)});
  for(const [i,x]of candidate)visit([...S,x],[...path,i]);
 }
 for(let a=1;a<s;a++){const S=[z,w[0],w[s],w[a]];if(!valid(S))continue;const E=edges(S);for(let y=0;y<n;y++){const u=plus(w[a],w[y]);if(S.some(q=>key(q)===key(u))||!valid([...S,u])||S.slice(0,3).some(q=>get(minus(u,q)).ray))continue;visit([...S,u],[a,y]);}}
 return rows;
}export function ambientPaths(M,rows){
 const mod=(a,m)=>(a%m+m)%m,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const ns=new Set;for(let mask=0;mask<64;mask++){const p=[3,5,7,11,13,17].filter((_,i)=>mask>>i&1);if(p.reduce((s,p)=>s+p-2,0)>16)continue;const R=p.reduce((s,p)=>s*p,2),base=M*R/gcd(M,R);for(let d=1;d<=4;d++)for(let n=1;n<=base*d;n++)if(base*d%n===0&&M%n)ns.add(n);}
 const orders=[...ns].sort((a,b)=>a-b),table=rows.map(x=>({...x,tested:0,passed:[]})),hs=[1,19,23,29,31];
 for(const n of orders){const L=M*n/gcd(M,n),scale=L/M,step=L/n,fs=[split(L,0),split(L,1)];if(hs.some(h=>gcd(h,L)!==1))throw Error('nonunit');
  for(const row of table){if(row.rule.refs.length!==1||row.rule.refs[0].length>2||row.rule.W.length>3)throw Error('out-of-budget reference');
   const FF=fs.map(F=>{const ls=(xs,h)=>xs.reduce((s,x)=>(s+F.W[mod(x*scale*h,L)])%F.ell,0);
    return {...F,ref:hs.map(h=>[ls(row.rule.refs[0],h),ls(row.rule.refs[0],-h),ls(row.rule.W,h),ls(row.rule.W,-h)])};});
   for(let j=1;j<n;j++){if(gcd(j,n)!==1)continue;const e=j*step;if(row.dirs.some(d=>{const delta=mod(e-d*scale,L);return 6*Math.min(delta,L-delta)>L;}))continue;row.tested++;
    function ok(F,relative){const {ell,W,pow,ref}=F;let A,B;
     for(let i=0;i<hs.length;i++){const h=hs[i],[t,tc,w,wc]=ref[i];const a=mod(W[mod(e*h,L)]-t,ell)*(relative?wc:1)%ell,b=mod(W[mod(-e*h,L)]-tc,ell)*(relative?w:1)%ell;if(!i){A=a;B=b;if(pow(a,L)!==pow(b,L))return false;}else if(a*pow(B,h)%ell!==b*pow(A,h)%ell)return false;}return true;}
     if([false,true].some(rel=>FF.every(F=>ok(F,rel))))row.passed.push([n,j]);}
  }}
 return {orders,table};
}
export function maximalCharts(rows){
 const G=phaseGraph(30),{w,z,plus,minus,mult,conj,key,get,invariant,edges}=G,s=5,one=w[0];
 const codes=new Map,vs=[],addresses=[];function add(v,where){const k=key(v);if(!codes.has(k)){codes.set(k,vs.length);vs.push(v);addresses.push(where);}return codes.get(k);}
 for(const [i,v]of [z,one,w[s]].entries())add(v,['triangle',i]);
 const paths=[[1],[2],[3],[4],...rows.map(r=>r.path)];
 for(const path of paths){const u=path.reduce((a,i)=>plus(a,w[i]),z);for(let h=0;h<3;h++){const v=plus([z,one,w[s]][h],mult(w[h*10],u));add(v,[h,...path]);}}
 const tilts=[],cls=vs.map((v,i)=>vs.map((q,j)=>-3));
 for(let i=0;i<vs.length;i++)for(let j=0;j<i;j++){const a=minus(vs[i],vs[j]),g=get(a);let c=-2;
  if(g.norm===1&&!g.long)c=-1;else if(g.norm>1&&!invariant(a)){c=tilts.findIndex(t=>invariant(mult(a,conj(t))));if(c<0){c=tilts.length;tilts.push(a);}}
  cls[i][j]=cls[j][i]=c;}
 const cores=new Map,stats=[];for(let k=-1;k<tilts.length;k++){const ok=(i,j)=>i!==j&&(cls[i][j]===-1||cls[i][j]===k),v=Array.from({length:vs.length-3},(_,j)=>j+3).filter(i=>[0,1,2].every(j=>ok(i,j)));
  let maximal=0,positive=0,largest=0;
  function check(R){maximal++;largest=Math.max(largest,R.length);const V=R.map(i=>vs[i]),E=edges(V);let comp=new Set([0]),queue=[0];for(let t=0;t<queue.length;t++)for(const j of E[queue[t]])if(!comp.has(j)){comp.add(j);queue.push(j);}
   for(;;){const leaf=[...comp].filter(i=>E[i].filter(j=>comp.has(j)).length<2);if(!leaf.length)break;for(const x of leaf)comp.delete(x);}
   const es=[...comp].reduce((v,i)=>v+E[i].filter(j=>comp.has(j)).length,0)/2;if(es<=comp.size)return;positive++;const c=[...comp].map(i=>R[i]).sort((a,b)=>a-b),id=c.join(',');if(!cores.has(id))cores.set(id,{vertices:c,addresses:c.map(i=>addresses[i]),size:c.length,edges:es,phase:k});}
  function bron(R,P,X){if(!P.length&&!X.length){check(R);return;}
   const pivot=[...P,...X].sort((i,j)=>P.filter(v=>ok(j,v)).length-P.filter(v=>ok(i,v)).length)[0];
   for(const u of P.filter(i=>!ok(pivot,i))){bron([...R,u],P.filter(j=>ok(u,j)),X.filter(j=>ok(u,j)));P=P.filter(j=>j!==u);X=[...X,u];}}
  bron([0,1,2],v,[]);stats.push({k,vertices:v.length,maximal,positive,largest});
 }
 return {vertices:vs.length,addresses,tilts:tilts.length,stats,cores:[...cores.values()]};
}export function subcores(input){
 const G=phaseGraph(30),{w,z,plus,minus,mult,conj,key,edges}=G,alph=[z,w[0],w[5]];
 const vs=input.addresses.map(([h,...p])=>h==='triangle'?alph[p[0]]:plus(alph[h],mult(w[10*h],p.reduce((s,e)=>plus(s,w[e]),z))));
 const all=new Map,models=new Map;
 function canonical(V){let best;for(const b of [false,true])for(const wj of w)for(const o of V){const q=V.map(x=>{const d=minus(x,o);return key(mult(wj,b?conj(d):d));}).sort().join('|');if(best===undefined||q<best)best=q;}return best;}
 for(const chart of input.cores)for(let mask=0;mask<2**chart.vertices.length;mask++){
   const list=chart.vertices.filter((_,i)=>mask>>i&1);if(list.length<3)continue;const E=edges(list.map(i=>vs[i])),e=E.reduce((s,v)=>s+v.length,0)/2;if(e<=list.length||!E.every(a=>a.length>=2))continue;
   const component=new Set([0]);for(const i of component)for(const j of E[i])component.add(j);if(component.size!==list.length)continue;
   const k=list.join(',');if(all.has(k))continue;const V=list.map(i=>vs[i]),c=canonical(V),type=models.has(c)?models.get(c):models.size;if(!models.has(c))models.set(c,type);all.set(k,{list,type,v:list.length,e,addresses:list.map(i=>input.addresses[i])});}
 const retained=[...all.values()];const samples=[];for(const t of models.values()){const a=retained.find(x=>x.type===t),others=retained.filter(x=>x.type===t),subtypes=[...new Set(retained.filter(y=>y.v<a.v&&y.list.every(k=>a.list.includes(k))).map(y=>y.type))];samples.push({...a,occurrences:others.length,subtypes});}
 return {charts:retained.length,samples};
}export function ambientExact(ambient){const G=phaseGraph(60),{w,z,plus,minus,get,valid,key}=G;const results=[];for(const row of ambient.table)for(const [n,j]of row.passed){if(60%n)throw Error('off-sixtieth-grid survivor');const pts=[z,w[0],w[10]];let u=z;for(const d of row.path){u=plus(u,w[2*d]);pts.push(u);}const v=plus(u,w[60*j/n]);results.push({path:row.path,n,j,valid:valid([...pts,v]),edge:pts.map(y=>get(minus(v,y)).ray)});}return results;}
export function comparePrimary(input,cs){const G=phaseGraph(30),{w,z,plus,minus,mult,conj,key}=G,alpha=[z,w[0],w[5]],out=[];for(const sm of input.samples){if(sm.v!==7)continue;const loc=sm.addresses.map(([h,...p])=>h==='triangle'?alpha[p[0]]:plus(alpha[h],mult(w[10*h],p.reduce((s,e)=>plus(s,w[e]),z))));const set=new Set(loc.map(key));for(const row of cs){let match;for(const refl of [false,true]){if(match)break;for(let u=0;u<30;u++){if(match)break;for(const t of loc){const vv=row.pts.map(q=>plus(t,mult(w[u],refl?conj(q):q)));if(vv.every(q=>set.has(key(q)))){match={u,refl,offset:t};break;}}}}if(match)out.push({type:sm.type,sourceFan:row.S,sample:row.i,match});}}return out;}
