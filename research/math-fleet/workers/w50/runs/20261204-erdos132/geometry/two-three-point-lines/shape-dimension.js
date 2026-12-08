'use strict';
const B=require('../four-six-ruler/observer-bank.js'),D=require('../four-six-ruler/double-seed-projection.js'),F=require('../centered-square/full-seed.js');
const edges=[[0,1],[0,2],[1,2],[0,3],[0,4],[3,4],[1,3],[2,3],[1,4],[2,4]],edge=(u,v)=>edges.findIndex(([i,j])=>i===Math.min(u,v)&&j===Math.max(u,v));
function patterns(){const action=[];for(const s of [false,true])for(const a of [false,true])for(const b of [false,true]){const u=a?[2,1]:[1,2],v=b?[4,3]:[3,4],p=[0,...(s?v:u),...(s?u:v)];action.push(edges.map(([i,j])=>edge(p[i],p[j])));}
 const seen=new Set(),out=[];function go(row,k){if(row.length===10){const id=row.join('');if(seen.has(id))return;out.push(row);for(const a of action){const m=new Map();seen.add(a.map(i=>{const v=row[i];if(!m.has(v))m.set(v,m.size);return m.get(v);}).join(''));}return;}for(let v=0;v<Math.min(8,k+1);v++){if((row.length===2||row.length===5)&&v===row.at(-1)&&v===row.at(-2))continue;go([...row,v],Math.max(k,v+1));}}go([],0);return out;}
const {sub,mul,sq,sc}=F,O=[1n],zero=[],a=[0n,1n],b=D.pack([[],[1n]]),A=sq(a),B2=sq(b),am=sq(sub(a,O)),bm=sq(sub(b,O)),Q=[[O,zero,zero],[A,zero,zero],[am,zero,zero],[zero,O,zero],[zero,B2,zero],[zero,bm,zero],[O,O,[-2n]],[A,O,sc(a,-2)],[O,B2,sc(b,-2)],[A,B2,sc(mul(a,b),-2)]];
const guard=[a,sub(a,O),b,sub(b,O)],minor=(r,s,x,y)=>sub(mul(r[x],s[y]),mul(r[y],s[x])),cache=new Map();const diff=Q.map((r,i)=>Q.map((s,j)=>r.map((p,k)=>sub(p,s[k]))));
function gcd(h,p){if(h.length===1||!p.length)return h;const q=B.P.primitiveZ(p);if(!h.length)return q;const key=h.join()+'|'+q.join();if(!cache.has(key))cache.set(key,D.gcd(h,q));return cache.get(key);}
function retract(h){for(const f of guard)if(h.length>1)h=D.strip(h,f);return h;}
function result(row){const m=new Map(),R=[];for(let i=0;i<10;i++){const k=row[i];if(m.has(k))R.push(diff[i][m.get(k)]);else m.set(k,i);}let h=[],g=[],rankThree=false,rankTwo=false;
 for(let i=0;i<R.length;i++)for(let j=0;j<i;j++){const A=R[i],C=R[j],m0=minor(A,C,1,2),m1=minor(A,C,2,0),m2=minor(A,C,0,1);for(const u of [m0,m1,m2]){if(u.length)rankTwo=true;h=gcd(h,u);}
  for(let k=0;k<j;k++){const r=R[k],p=F.add(F.add(mul(r[0],m0),mul(r[1],m1)),mul(r[2],m2));if(p.length)rankThree=true;g=gcd(g,p);}}
 h=retract(h);g=retract(g);const twoAP=new Set(row.slice(0,3)).size===2&&new Set(row.slice(3,6)).size===2;
 return {k:m.size,twoAP,numberRatiosGeneric:!rankThree,rankOneCurve:!rankTwo||h.length>1,threeMinorGcd:rankThree?(g.length>1?1:0):2,
   hostDegreeUpper:twoAP||!rankThree||!rankTwo||h.length>1?2:1};}
function genericRatios(row){const first=new Map(),R=[];for(let i=0;i<10;i++){const k=row[i];if(first.has(k))R.push(diff[i][first.get(k)]);else first.set(k,i);}
 for(let i=0;i<R.length;i++)for(let j=0;j<i;j++){const r=R[i],s=R[j],d=minor(r,s,1,2);if(!d.length)continue;const t=minor(r,s,2,0),c=minor(r,s,0,1),H=sub(mul(t,d),sq(c));if(!t.length||!H.length)return false;
  const W=Q.map(q=>F.add(F.add(mul(q[0],d),mul(q[1],t)),mul(q[2],c)));for(let a=0;a<10;a++)for(let b=0;b<a;b++)if((row[a]===row[b])!==(!sub(W[a],W[b]).length))return false;return true;}return false;}
function census(start,end){const p=patterns(),out=[];for(let i=start;i<Math.min(end,p.length);i++)out.push(result(p[i]));return {start,end:Math.min(end,p.length),out};}
module.exports={patterns,result,census,genericRatios};