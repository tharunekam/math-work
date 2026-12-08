/* Strict mutual-distance check for the calibrated/intersection bank. */
'use strict';
const {combined,squarefree,number}=require('./four-color-banks');
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;}
function radicalTerms(n){const [a,b,z,d]=n.split(',').map(BigInt);return {a,b,z,d};}
function distance(p,q,S){
 const ps=p.key.split('|').map(radicalTerms),qs=q.key.split('|').map(radicalTerms);
 let common=1n;for(const v of [...ps,...qs])common=common/gcd(common,v.d)*v.d;
 const T=new Map();
 for(let k=0;k<2;k++){
  const p=ps[k],q=qs[k],u=new Map(),put=(j,v)=>u.set(j,(u.get(j)||0n)+v);
  put(1n,p.a*(common/p.d)-q.a*(common/q.d));if(p.b)put(p.z,p.b*(common/p.d));if(q.b)put(q.z,-q.b*(common/q.d));
  for(const [z,a] of u)for(const [w,b] of u){const g=gcd(z,w),j=(z/g)*(w/g);T.set(j,(T.get(j)||0n)+g*a*b*BigInt(k?S:1));}
 }
 const den=common*common;let d=den;for(const val of T.values())d=gcd(d,val);
 const rows=[...T].filter(([,x])=>x!==0n).sort((a,b)=>a[0]<b[0]?-1:1).map(([z,a])=>z+':'+(a/d));
 return rows.join(';')+'/'+(den/d);
}
function canonical(key){const {a,b,z,d}=radicalTerms(key);const rows=[];if(a)rows.push('1:'+a);if(b)rows.push(z+':'+b);return rows.join(';')+'/'+d;}
function unions(masks,cap=4){const all=new Map([['',[]]]);let work=[[]];while(work.length){const nxt=[];for(const a of work)for(const b of masks){
  const s=[...new Set([...a,...b])].sort(),k=s.join('|');if(s.length<=cap&&!all.has(k)){all.set(k,s);nxt.push(s);}
 }work=nxt;}return [...all.values()];}
function orientations(points,pins){
 const raw=pins.map(([x,y])=>({key:number(x,0,0,1)+'|'+number(y,0,0,1)})).concat(points);
 const q=raw.map(p=>p.key.split('|').map(radicalTerms));
 let den=1n;for(const pt of q)for(const e of pt)den=den/gcd(den,e.d)*e.d;
 const X=q.map(pt=>pt.map(e=>{const z=new Map([[1n,e.a*(den/e.d)]]);if(e.b)z.set(e.z,e.b*(den/e.d));return z;}));
 function diff(a,b){const t=new Map(a);for(const [k,v] of b)t.set(k,(t.get(k)||0n)-v);return t;}
 const size=raw.length,tab=new Uint8Array(size**3);
 for(let k=2;k<size;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
  const t=new Map();for(let s=0;s<2;s++){
   const a=diff(X[j][s],X[i][s]),b=diff(X[k][1-s],X[i][1-s]);
   for(const [u,av] of a)for(const [v,bv] of b){const g=gcd(u,v),z=(u/g)*(v/g);t.set(z,(t.get(z)||0n)+(s?-1n:1n)*g*av*bv);}
  }
  if([...t.values()].every(a=>a===0n)){
   for(const [p,r,s] of [[i,j,k],[j,i,k],[k,j,i],[i,k,j],[j,k,i],[k,i,j]])tab[(p*size+r)*size+s]=1;
  }
 }
 return (i,j,k)=>tab[(i*size+j)*size+k]===1;
}
function possible(points,S,fixed,room,limit,pins){
 if(points.length<limit)return false;
 const col=orientations(points,pins);
 const label=points.map((p,i)=>points.slice(0,i).map(q=>distance(p,q,S)));
 function dfs(cand,chosen,extra){
  if(chosen.length>=limit)return true;
  for(let j=0;j<cand.length;j++){if(chosen.length+cand.length-j<limit)return false;
   const p=cand[j],next=new Set(extra);for(const q of chosen){const e=label[p][q];if(!fixed.has(e))next.add(e);}
   if(next.size>room)continue;const prev=[0,1,2,3,4,5,...chosen.map(i=>i+6)];let forbidden=false;
   for(let i=0;i<prev.length&&!forbidden;i++)for(let j=0;j<i&&!forbidden;j++)if(col(prev[i],prev[j],p+6))for(let k=0;k<j;k++)if(col(prev[i],prev[j],prev[k])){forbidden=true;break;}
   if(!forbidden&&dfs(cand.slice(j+1),[...chosen,p],next))return true;
  }
  return false;
 }
 return dfs(points.map((_,i)=>i),[],new Set());
}
function grade(h,H,limit=11,board=null,cap=4){
 const B=combined(h,H,board,cap),maskList=[...new Map(B.points.map(p=>[p.fresh.join('|'),p.fresh])).values()],U=unions(maskList,cap);
 const old=B.V.map(v=>canonical(number(v,0,0,1)));let checked=0,survive=0,maxCandidates=0;
 for(const u of U){
  const pts=B.points.filter(p=>p.fresh.every(v=>u.includes(v)));maxCandidates=Math.max(maxCandidates,pts.length);
  if(pts.length<limit)continue;checked++;
  if(possible(pts,B.S,new Set([...old,...u.map(canonical)]),cap-u.length,limit,B.P))survive++;
 }
 return {h,H,bank:B.points.length,calibrated:B.calibrated,unions:U.length,maxCandidates,limit,checked,survive};
}
module.exports={canonical,distance,unions,possible,grade};
if(require.main===module)for(const [h,H] of [[0,1],[0,3],[0,4],[1,1],[1,2],[1,4]])console.log(JSON.stringify(grade(h,H)));
