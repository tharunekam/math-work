'use strict';
const {angleTest}=require('./convex-angle-order.js');
function combinations(a,k){
  function* from(j,part){
    if(part.length===k){yield part;return;}
    for(let i=j;i<=a.length-k+part.length;i++)yield* from(i+1,[...part,a[i]]);
  }
  return from(0,[]);
}
const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
function hull(q){
  function half(s){const r=[];for(const p of s){while(r.length>1&&cross(r.at(-2),r.at(-1),p)<=0)r.pop();r.push(p);}return r.slice(0,-1);}
  return [...half(q),...half(q.slice().reverse())];
}
const norm=p=>p[0]**2+p[1]**2;
function circular(p){
  const [a,b,c]=p,det=cross(a,b,c);
  const A=norm(b)-norm(a),B=norm(c)-norm(a);
  const X=A*(c[1]-a[1])-B*(b[1]-a[1]),Y=B*(b[0]-a[0])-A*(c[0]-a[0]);
  return p.every(q=>det*(norm(q)-norm(a))===X*(q[0]-a[0])+Y*(q[1]-a[1]));
}
function grade() {
  const grid=Array.from({length:16},(_,i)=>[Math.floor(i/4),i%4]);
  const count={};
  for(const n of [4,5,6,7]){
    const test=angleTest(n,5), unrestricted=angleTest(n,n+1);
    let instances=0, detected=0, exact=0;
    for(const set of combinations(grid,n)){
      const p=hull(set);
      if(p.length!==n)continue;
      const lengths=[...combinations(p,2)].map(([a,b])=>(a[0]-b[0])**2+(a[1]-b[1])**2);
      const hues=[...new Set(lengths)].sort((a,b)=>a-b);if(hues.length>8)continue;
      const dom=lengths.map(v=>1<<hues.indexOf(v));
      if(unrestricted(dom)!==null)throw Error('rejected a realized convex rank word');
      const circle=[...combinations(p,5)].some(circular), v=test(dom);
      if(v!==null && (v!=='convex-angle-circle'||!circle))throw Error('false circle');
      instances++;detected+=Number(v!==null);exact+=Number(circle);
    }
    count[n]={instances,detected,actual_five_on_one_circle:exact};
  }
  return count;
}
module.exports={grade};
if(require.main===module)console.log(JSON.stringify(grade(),null,2));
