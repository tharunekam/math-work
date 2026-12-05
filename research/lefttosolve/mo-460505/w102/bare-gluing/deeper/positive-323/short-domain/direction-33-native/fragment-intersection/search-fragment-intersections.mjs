import {prepareMarkedEvidence,verifyMarkedLeaf} from './verify-fragment-contradiction.mjs';
import {pathToFileURL} from 'node:url';

export function solveMarkedIntersection(env,k,index,options={}) {
 const {G,bare,positives,secondary,primary,baseDefects,p1Outside,negative}=env;
 const {add,sub,rep,opp,N}=G,F=positives.length, root=2;
 const T=baseDefects.slice(),X=positives.map(a=>a.slice()),inside=X.map(a=>new Set(a));
 for(const [d,t] of [...primary,...secondary]){if(T[d]>=0&&T[d]!==t)throw Error('invalid signed host');T[d]=T[opp[d]]=t;}
 const steps=[],relevant=new Map();
 const cell=(f,x)=>f*N+x;
 const addProof=(step,parents)=>{const i=steps.length;steps.push({step,parents:[...new Set(parents.filter(n=>n!==undefined))]});return i;};
 const lineProof=new Map(),p=(f,x)=>relevant.get(cell(f,x)),ext=(f,x)=>bare[cell(f,x)]===2||f===root&&p1Outside.has(x);
 const neg=(d,t)=>{const j=N*d+t;return !!(negative[j>>3]>>(j&7)&1);};
 function finish(leaf){const need=new Set();function rec(i){if(need.has(i))return;need.add(i);for(const u of steps[i].parents)rec(u);}rec(leaf);return {status:'excluded',kind:steps[leaf].step[0],trace:steps.filter((_,i)=>need.has(i)).map(r=>r.step)};}
 function close(){for(let f=0;f<F;f++){const list=X[f];for(let i=1;i<list.length;i++)for(let j=0;j<i;j++){const x=list[j],y=list[i],d=rep[sub(x,y)],t=T[d];if(t<0)continue;const z=sub(t,add(x,y));if(inside[f].has(z))continue;
   const h=addProof(['join',f,x,y,z],[p(f,x),p(f,y),lineProof.get(d)]);relevant.set(cell(f,z),h);
   if(ext(f,z))return finish(addProof(['outside',f,z],[h]));
   list.push(z);inside[f].add(z);if(list.length===28)return finish(addProof(['capacity',f,list.slice()],[...list.map(a=>p(f,a))]));}
 }return null;}
 function stepLine(){
  const triIndex=new Map(),seen=new Set(),pairsByAxis=Array.from({length:N},()=>[]),hosts=[new Map(primary),new Map(secondary)];
  for(let f=0;f<F;f++){const A=X[f];for(let i=1;i<A.length;i++)for(let j=0;j<i;j++){const x=A[j],y=A[i];pairsByAxis[rep[sub(x,y)]].push([f,x,y]);}}
  function assess(a,b,w){if(a===b&&!w)return null;const k=(a*F+b)*N+w,ki=(b*F+a)*N+opp[w],key=Math.min(k,ki);if(seen.has(key))return null;seen.add(key);
   const common=X[a].filter(x=>inside[b].has(add(x,w)));
   if(common.length<3)return null;
   let side=0,apart=X[a].find(x=>ext(b,add(x,w)));if(apart===undefined){side=1;apart=X[b].find(y=>ext(a,sub(y,w)));}
   if(apart===undefined)return null;
   const deps=common.flatMap(x=>[p(a,x),p(b,add(x,w))]);deps.push(side?p(b,apart):p(a,apart));
   const args=[a,b,w,side,apart,common.slice(0,4)];
   if(common.length>=4)return {end:finish(addProof(['cross_four',...args],deps))};
   const [x,y,z]=common,t=add(x,add(y,z)),axes=[...new Set([rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)]])].sort((l,r)=>l-r);
   const fixed=axes.find(d=>T[d]>=0&&T[d]!==t);
   if(fixed!==undefined){deps.push(lineProof.get(fixed));return {end:finish(addProof(['cross_fixed',...args,fixed,t],deps))};}
   const negHit=axes.find(d=>neg(d,t));if(negHit!==undefined)return {end:finish(addProof(['cross_negative',...args,negHit,t],deps))};
   if(t){const points=[...axes,rep[t]];for(const [n,H] of hosts.entries()){
     const incident=points.find(d=>H.has(d));if(incident!==undefined&&H.get(axes[0])!==t)return {end:finish(addProof(['cross_fixed_host',...args,n,incident,axes[0],t],deps))};
   }}
   if(axes.every(d=>T[d]===t))return null;
   for(const d of axes)for(const [h,u,v] of pairsByAxis[d]){const e=sub(t,add(u,v));if(ext(h,e)){
     deps.push(p(h,u),p(h,v));return {end:finish(addProof(['cross_physical',...args,d,t,h,u,v,e],deps))};
   }}
   const h=addProof(['cross_line',...args,axes,t],deps);for(const d of axes){if(T[d]<0)lineProof.set(d,h);T[d]=T[opp[d]]=t;}
   return {newLine:true};
  }
  for(let f=0;f<F;f++){const A=X[f];for(let i=2;i<A.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
    const triple=[A[i],A[j],A[k]],t=add(triple[0],add(triple[1],triple[2]));if(T[rep[sub(triple[0],triple[1])]]===t)continue;
    let least=Infinity,orig=[];for(let h=0;h<3;h++){const a=sub(triple[(h+1)%3],triple[h]),b=sub(triple[(h+2)%3],triple[h]),s=N*Math.min(a,b)+Math.max(a,b);if(s<least){least=s;orig=[];}if(s===least)orig.push(triple[h]);}
    let old=triIndex.get(least);if(!old)triIndex.set(least,old=[]);
    for(const o of orig){let r=assess(f,f,sub(o,orig[0]));if(r)return r;for(const [v,e] of old){r=assess(v,f,sub(o,e));if(r)return r;}}
    old.push([f,orig[0]]);
  }}return {newLine:false};
 } let additional=0;
 for(let round=0;round<(options.roundLimit||24);round++){const end=close();if(end)return end;const step=stepLine();if(step.end)return step.end;if(!step.newLine)return {status:'bounded',additional,marked_size:X[root].length,derived_memberships:relevant.size};additional++;}
 return {status:'bounded',additional,marked_size:X[root].length,derived_memberships:relevant.size,round_limit:true};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
 const [k0,...index]=process.argv.slice(2),k=Number(k0);if(![1660,1664].includes(k)||!index.length)throw Error('Usage: node search-fragment-intersections.mjs 1660|1664 INDEX...');
 const E=prepareMarkedEvidence(k);
 for(const value of index){const i=Number(value),q=E.cases[i];if(!q||q.outcome!=='retained')throw Error('Index is not a retained native root');
 const env={...E,secondary:q.cells},proof=solveMarkedIntersection(env,k,i);
 let physical_replay=null;if(proof.status==='excluded')physical_replay=verifyMarkedLeaf(env,proof);
 console.log(JSON.stringify({specimen:323,condition:[1297,33],primary_template:k,native_axis:35,native_total:112,native_index:i,secondary_table:q.cells,proof,physical_replay}));
 }
}
