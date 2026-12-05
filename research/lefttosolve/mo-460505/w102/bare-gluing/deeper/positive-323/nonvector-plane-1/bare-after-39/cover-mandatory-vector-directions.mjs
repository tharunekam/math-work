import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function vectorExactCover(A,initial,model,roster){
 const {plus,minus,neg,rep,axis}=A,N=2187,hs=roster.hosts,len=hs.length,K=new Set(),I=new Set(model.points);
 for(const [d,t] of initial)if(t){K.add(d);K.add(rep[t]);}
 for(let i=1;i<27;i++)for(let j=0;j<i;j++){const x=model.points[i],y=model.points[j],d=axis(x,y);if(d!==model.period){if(I.has(neg[plus(x,y)]))throw Error('unguarded second affine-line direction');K.add(d);}}
 const groups=Array.from({length:N},()=>[]),signedGroups=new Map(),required=[...K].sort((a,b)=>a-b),locked=hs.map(([ds,os])=>{const v=new Set();for(const l of os){const d=Math.floor(l/N),t=l%N;for(const x of [d,rep[plus(d,t)],rep[minus(d,t)],rep[t]])v.add(x);}return v;});
 for(let h=0;h<len;h++){for(const d of hs[h][0])groups[d].push(h);for(const l of hs[h][1]){if(!signedGroups.has(l))signedGroups.set(l,[]);signedGroups.get(l).push(h);}}
 const clash=[],hits=new Int32Array(len),tag=new Int32Array(len);
 for(let h=0;h<len;h++){const bad=[],cur=h+1;for(const d of hs[h][0])for(const g of groups[d])if(g!==h){
   if(tag[g]!==cur){tag[g]=cur;hits[g]=0;}
   if(hits[g]===-1)continue;hits[g]++;if(hits[g]>1||K.has(d)||locked[h].has(d)||locked[g].has(d)){hits[g]=-1;bad.push(g);}
 }clash.push(bad);}
 const initialOrbits=new Set();for(const [d,t] of initial)if(t)initialOrbits.add(N*Math.min(d,rep[plus(d,t)],rep[minus(d,t)])+t);
 function propagate(path,clauses=[],excluded=[]){
  const no=new Uint8Array(len),yes=new Set(),fixed=new Set(initialOrbits),forbid=new Set(excluded),short=new Set([1,model.period]);fixed.add(model.period*N);
  const covered=new Uint8Array(N),owners=new Int16Array(N).fill(-1);let dead=null,changed=true;
  function drop(h){if(yes.has(h)){dead=['selected prohibited host',h];return;}if(!no[h]){no[h]=1;changed=true;}}
  function choose(h){
    if(yes.has(h))return;
    if(no[h]){dead=['incompatible selected vector spaces',h];return;}
    yes.add(h);changed=true;for(const d of hs[h][0]){
      if(K.has(d))covered[d]=1;
      const owner=owners[d];if(owner>=0&&!short.has(d)){
        for(const q of short)if(short.has(rep[plus(d,q)])||short.has(rep[minus(d,q)])){dead=['three collinear shared shorts',d,q];return;}
        short.add(d);
      }else if(owner<0)owners[d]=h;
    }
    for(const l of hs[h][1])fixed.add(l);
    for(const a of clash[h])drop(a);
  }
  for(const h of path){if(!Number.isSafeInteger(h)||h<0||h>=len)throw Error('unknown vector host');choose(h);if(dead)return {dead};}
  let best;
  for(let iter=0;changed&&!dead;iter++){
    if(iter>len+400)throw Error('cover propagation did not stabilize');changed=false;best=null;
    for(const c of clauses){
       const open=c.cells.filter(l=>!fixed.has(l));if(!open.length)return {dead:['signed ambient clause',c.cells]};
       if(open.length===1&&!forbid.has(open[0])){changed=true;forbid.add(open[0]);}
    }
    for(const l of forbid)for(const h of signedGroups.get(l)||[])drop(h);
    if(dead)break;
    for(const d of required)if(!covered[d]){
      const aa=groups[d].filter(h=>!no[h]);if(!aa.length)return {dead:['uncovered nonshort direction',d]};
      if(aa.length===1){choose(aa[0]);if(dead)break;continue;}
      if(!best||aa.length<best[1].length)best=[d,aa];
      for(const l of hs[aa[0]][1])if(!fixed.has(l)&&aa.every(h=>hs[h][1].includes(l))){fixed.add(l);changed=true;}
    }
  }
  if(dead)return {dead};
  return {chosen:[...yes],fixed:[...fixed].filter(l=>l!==model.period*N),split:best,short:[...short]};
 }
 return {propagate,clash,labels:[...signedGroups.keys()],required,hosts:hs};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const r=JSON.parse(readFileSync(process.argv[2])),e=literalSpecimen323(),m=e.models.find(r0=>r0.period===r.period),c=vectorExactCover(e.A,e.orig,m,r);const result=c.propagate([]);
 console.log(JSON.stringify({period:r.period,known_nonshort_axes:c.required.length,root:result}));
}
