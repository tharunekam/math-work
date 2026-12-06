'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {productBounds}=require('./modular-hexagons.cjs');
function terminalCharts(rec){
 const {n,matrices}=rec, pos=x=>(x%n+n)%n;
 function canon(x,ring){let y=ring?x.map(pos):x,z=y.map(t=>ring?pos(-t):-t);for(let j=0;j<4;j++)if(y[j]!==z[j])return y[j]<z[j]?y:z;return y;}
 function step([a,b,c,d],m){switch(m){case 0:return[-c,-d,a,b];case 1:return[a+c,b+d,c,d];case 2:return[a-c,b-d,c,d];case 3:return[b,-a,d,-c];case 4:return[a,b+a,c,d+c];case 5:return[a,b-a,c,d-c];}}
 let U=new Map, E=new Map, selected=new Map;function add(k,edge){if(!E.has(k))E.set(k,[]);E.get(k).push(edge)}
 for(let v of matrices){let x=canon(v,true),key=x.join();selected.set(key,1+(selected.get(key)||0));U.set(key,x);}
 const inv=[0,2,1,3,5,4];
 for(let [u,x]of U)for(let m=0;m<6;m++){let v=canon(step(x,m),true).join();add(u,[v,m]);add(v,[u,inv[m]]);}
 function mul(a,b){return canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],false);}
 function inverse([a,b,c,d]){return [d,-b,-c,a];}
 function finiteHolonomy(gens){
 const id=canon([1,0,0,1],false);
 for(let ix=0;ix<2;ix++){
   let seed=null;
   for(let pair of gens){let m=pair[ix];if(m.join()===id.join())continue;
     if(Math.abs(m[0]+m[3])>1)return 0;
     if(seed && m.join()!==seed.join() && m.join()!==canon(inverse(seed),false).join())return 0;
     seed=m;
   }
 }
 let group=[[id,id]],seen=new Set([group[0].join()]);
 for(let i=0;i<group.length;i++)for(let [l,r]of gens){let [a,b]=group[i],pair=[mul(a,l),mul(r,b)],key=pair.join();
  if(!seen.has(key)){seen.add(key);group.push(pair);if(group.length>9)throw Error('unexpected finite group');}}
 return group.length;
 }
 let seen=new Map,parts=[];for(let k of U.keys()){if(seen.has(k))continue;
 let id=[1,0,0,1],q=[k],mass=0,proj=0,twice=0,good=true,gens=[];seen.set(k,[canon(id,false),canon(id,false)]);
 for(let z=0;z<q.length;z++){let u=q[z],[a,b]=seen.get(u),s=selected.get(u)||0;if(s){proj++;mass+=s;if(s===2)twice++;}
  for(let[v,m]of E.get(u)){let A=m<3?canon(step(a,m),false):a,B=m<3?b:canon(step(b,m),false);if([...A,...B].some(t=>!Number.isSafeInteger(t)))throw Error('unsafe lift');
   if(!seen.has(v)){seen.set(v,[A,B]);q.push(v)}else{let [a0,b0]=seen.get(v);if(a0.join()!==A.join()||b0.join()!==B.join()){good=false;gens.push([mul(inverse(a0),A),mul(B,inverse(b0))]);}}}
 }let h=finiteHolonomy(gens), pairKey=(A,B)=>A.join()+':'+B.join();
 function defects(need){
  const targets=new Map();
  function record(v,A,B){if(!targets.has(v))targets.set(v,new Set());targets.get(v).add(pairKey(A,B));}
  for(let u of q)if((selected.get(u)||0)>=need){
    let x=U.get(u),[a,b]=seen.get(u);
    record(u,a,b);
    for(let m=0;m<6;m++)record(canon(step(x,m),true).join(),m<3?canon(step(a,m),false):a,m<3?b:canon(step(b,m),false));
  }
  return [...targets.values()].reduce((sum,seats)=>sum+seats.size-1,0);
 }
 parts.push({proj,mass,twice,good,h,def: [defects(1),defects(2)],neighbors:q.length});}return parts;
}
function analyze(rows){
 const P=productBounds(56).best;P[0]=0;
 const levels=[];const groups=new Map();let massTotal=0,boundTotal=0;
 for(const r of rows){const components=terminalCharts(r);let bound=0;
  for(const p of components){groups.set(p.h,(groups.get(p.h)||0)+1);
   for(const [size,defect] of [[p.proj,p.def[0]],[p.twice,p.def[1]]]){
    if(size>56)throw Error('profile needs extending');
    let b=P[size]-defect;
    if(p.h&&p.h*size<=56)b=Math.max(b,Math.ceil(P[p.h*size]/p.h));
    bound+=b;
   }
  }
  const mass=r.matrices.length;massTotal+=mass;boundTotal+=bound;
  levels.push({n:r.n,mass,bound});
 }
 const pass=q=>levels.filter(r=>r.bound>=q*r.mass).length;
 const failed=levels.filter(r=>r.bound<2*r.mass);
 if(rows.length!==197||massTotal!==2384||boundTotal!==8902||failed.length!==1||failed[0].n!==3||pass(2.5)!==193||pass(3)!==188)throw Error('census mismatch');
 return {massTotal,boundTotal,groups:[...groups].sort(),double:pass(2),fiveHalves:pass(2.5),triple:pass(3),failed};
}
if(require.main===module){const file=path.resolve(__dirname,'../../enumeration/terminal-bulk-3-199.jsonl');console.log(analyze(fs.readFileSync(file,'utf8').trim().split('\n').map(JSON.parse)));}
module.exports={terminalCharts,analyze};
