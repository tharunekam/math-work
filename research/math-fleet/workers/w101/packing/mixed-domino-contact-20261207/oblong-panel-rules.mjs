import { rectanglePanelIndex } from "./panel-splices.mjs";
function oblongPanelRules(geometry,oldRules,cap,first,last){
 const cut=rectanglePanelIndex(geometry,Math.max(160,cap)),shapes=new Map,bank=new Map,source=new Map,bound=cap+1;
 for(const [h,s,t] of geometry)if(!source.has(h))source.set(h,t);
 const key=(a,b)=>Math.min(a,b)+'x'+Math.max(a,b);
 function add(w,h,mask,recipe){if(w>bound||h>bound)return false;const k=key(w,h);if(!bank.has(k))bank.set(k,new Map);const a=bank.get(k);if(a.has(mask))return false;a.set(mask,recipe);return true;}
 for(const [sh,m]of cut.shapes){const [a,b]=sh.split('x').map(Number);if(b>bound)continue;for(const [mask,r]of m)add(a,b,mask,r);}
 for(let k=1;k<=cap;k++)add(k,k+1,1n<<BigInt(k-1),['unit',k]);
 function makeGroups(){const g=new Map;function add(w,h,v){if(!g.has(w))g.set(w,new Map);g.get(w).set(h,v);}for(const [sh,v]of bank){const [a,b]=sh.split('x').map(Number);add(a,b,v);if(a!==b)add(b,a,v);}return g;}
 const before=[...bank.values()].reduce((s,v)=>s+v.size,0),snap=new Map([...bank].map(([k,v])=>[k,new Map(v)]));
 const initial=new Map;for(const [sh,v]of snap){const [a,b]=sh.split('x').map(Number);for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){if(!initial.has(w))initial.set(w,[]);for(const [m,r]of v)initial.get(w).push([h,m,r]);}}
 let trial=0,composite=0;
 for(const [w,v]of initial)for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){const [h,m,r]=v[i],[d,n,q]=v[j];if(h+d>bound||m&n)continue;trial++;if(add(w,h+d,m|n,['join',w,h,d,r,q]))composite++;}
 const groups=makeGroups(),known=new Set(oldRules.map(([k,h])=>k+':'+h)),result=new Map;
 function resolve(r,w,h){if(r[0]==='unit'){const k=r[1];return w===k?[[k,0,0,k,k+1]]:[[k,0,0,k+1,k]];}
  if(r[0]==='join'){const [,a,b,c,l,u]=r,ts=[...resolve(l,a,b),...resolve(u,a,c).map(([k,x,y,U,V])=>[k,x,y+b,U,V])];return a===w?ts:ts.map(([k,x,y,U,V])=>[k,y,x,V,U]);}
  const [m,X,Y,A,B]=r,ts=source.get(m).filter(t=>t[1]>=X&&t[2]>=Y&&t[1]+t[3]<=X+A&&t[2]+t[4]<=Y+B).map(([k,x,y,U,V])=>[k,x-X,y-Y,U,V]);return A===w?ts:ts.map(([k,x,y,U,V])=>[k,y,x,V,U]);}
 function emit(k,m,r){const h=m.toString(16),id=k+':'+h;if(m>=(1n<<BigInt(k-1))||known.has(id)||result.has(id))return;const ts=resolve(r,k,k+1),cells=new Uint8Array(k*(k+1));let got=0n;
  for(const [l,x,y,w,d]of ts){const b=1n<<BigInt(l-1);if(got&b||Math.min(w,d)!==l||Math.max(w,d)!==l+1||x<0||y<0||x+w>k||y+d>k+1)throw Error('invalid rule');got|=b;for(let j=y;j<y+d;j++)for(let i=x;i<x+w;i++)if(++cells[j*k+i]!==1)throw Error('panel overlaps');}
  if(m!==got||!cells.every(v=>v===1))throw Error('rule gap');result.set(id,[k,h,ts]);}
 let tested=0;
 for(let k=first;k<=last;k++){
  for(const [m,r]of bank.get(key(k,k+1))||[])emit(k,m,r);
  for(const [w,h]of [[k,k+1],[k+1,k]]){const g=groups.get(w);if(!g)continue;for(let i=1;i<=h/2;i++){const A=g.get(i),B=g.get(h-i);if(!A||!B)continue;
   for(const [m,r]of A)for(const [n,q]of B){if(A===B&&m>=n)continue;tested++;if(m&n)continue;emit(k,m|n,['join',w,i,h-i,r,q]);}}}}
 return {cap,first,last,before,trial,composite,known:known.size,tested,novel:[...result.values()]};
}
export { oblongPanelRules };
