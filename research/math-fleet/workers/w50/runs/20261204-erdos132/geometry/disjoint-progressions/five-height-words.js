/* Height constraints when a site's local pin word first becomes realizable.
   Unknown labels have canonical order of first occurrence. The second coordinate
   used in the difference equations is S times the physical chart coordinate. */
'use strict';
const {add,sq,sc}=require('./rectangular-vertical.js');
const {nztrim,prodZ,diffZ,gcdZ,primitiveZ}=require('../six-higher-model-nine-projection.js');
const {sf}=require('./five-height-norms.js');
function grade(h,includeGeneric=false){
 const P=[[-2,0],[0,0],[2,0],[h-2,1],[h,1],[h+2,1]],N=P.map(([x,y])=>nztrim([BigInt(x*x),BigInt(y*y)]));
 const m=new Map();for(let j=0;j<6;j++)for(let i=0;i<j;i++){const x=P[j][0]-P[i][0],y=P[j][1]-P[i][1],d=nztrim([BigInt(x*x),BigInt(y*y)]);m.set(d.join(),d);}
 const old=[...m.values()],out=new Map(),summary={},generic=[],s=[0n,1n];let words=0;
 function record(cs,tag,w){
  const rows=cs.filter(x=>x.length);if(!rows.length){if(includeGeneric)generic.push(w.join(''));summary[tag+'-generic']=(summary[tag+'-generic']||0)+1;return;}
  const p=sf(rows.reduce(gcdZ));if(p.length<=1)return;const k=p.join();if(!out.has(k))out.set(k,{p:p.map(String),words:[]});
  out.get(k).words.push(w.join(''));summary[tag+'-exception']=(summary[tag+'-exception']||0)+1;
 }
 function inspect(w){
  words++;const g=[-1,-1,-1,-1],lines=[];for(let j=0;j<6;j++){const k=Math.max(0,w[j]-4);
   if(g[k]<0){g[k]=j;continue;}const i=g[k],delta=k?[]:diffZ(old[w[j]],old[w[i]]);
   lines.push({a:2*(P[j][0]-P[i][0]),b:2*(P[j][1]-P[i][1]),C:diffZ(diffZ(N[j],N[i]),delta)});
  }
  const l=lines[0],z=lines.find(v=>v.a*l.b!==v.b*l.a);
  if(!z){if(g[0]===-1)return;const cs=lines.map(v=>l.a?diffZ(sc(v.C,l.a),sc(l.C,v.a)):diffZ(sc(v.C,l.b),sc(l.C,v.b)));
   record(cs,'r1',w);return;}
  const d=l.a*z.b-l.b*z.a,p=diffZ(sc(l.C,z.b),sc(z.C,l.b)),q=diffZ(sc(z.C,l.a),sc(l.C,z.a));
  const cs=lines.map(v=>diffZ(add(sc(p,v.a),sc(q,v.b)),sc(v.C,d)));
  if(g[0]>=0){const i=g[0],[x,y]=P[i],f=diffZ(p,nztrim([BigInt(d*x)])),b=diffZ(q,sc(s,d*y));
   cs.push(diffZ(add(prodZ(s,sq(f)),sq(b)),sc(prodZ(s,old[w[i]]),d*d)));}
  record(cs,'r2',w);
 }
 function visit(w,k){if(w.length===6){inspect(w);return;}for(let i=0;i<Math.min(8,6+k);i++)visit([...w,i],Math.max(k,i-4));}
 visit([],0);return {h,words,summary,...(includeGeneric?{generic}:{}),supports:[...out.values()]};
}
module.exports={grade};
if(require.main===module)for(const h of [0,1])console.log(JSON.stringify(grade(h)));
