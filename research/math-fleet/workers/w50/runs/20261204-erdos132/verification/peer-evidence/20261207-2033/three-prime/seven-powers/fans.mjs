import {ring} from './ring.mjs';
export function audit(p,a,first=0,count=Infinity){const G=ring(p,a),n=G.m,b=Math.floor(n/6),rows=[];
 const possible=[];for(let x=1;x<=b;x++)for(let y=x+1;y<=b;y++)for(const f of [[0,x,y],...Array.from({length:b-y},(_,i)=>[0,x,y,y+1+i])]){
 if(new Set(f.map(k=>k%4)).size!==f.length||f.slice().reverse().map(t=>f.at(-1)-t).join(',')<f.join(','))continue;possible.push(f);}
 for(const f of possible.slice(first,first+count)){
  const S=[[],...f.map(i=>[i])];if(!G.allowed(S))continue;
  const inner=f.map(i=>f.some(j=>j!==i&&G.ray(G.sub([i],[j]))));const targets=new Map;
  for(let i=0;i<f.length;i++){const t=f[i];for(let k=-b;k<=b;k++){if(k%4===0)continue;const j=(t+n/2+k+n)%n,P=[t,j],key=G.canonical(P);
    if(S.some(x=>G.canonical(x)===key)||targets.has(key)||!G.allowed([...S,P]))continue;targets.set(key,P);}}
  const all=[...targets.values()],masks=all.map(P=>f.map(t=>G.ray(G.sub(P,[t]))));let best=inner.filter(Boolean).length,bad=null;
  function visit(cur,mask,off){best=Math.max(best,mask.filter(Boolean).length);if(best>2){bad=cur;return;}
    for(let j=off;j<all.length;j++){if(bad)break;if(!masks[j].some((v,i)=>v&&!mask[i]))continue;const Q=[...cur,all[j]];if(G.allowed([...S,...Q]))visit(Q,mask.map((v,i)=>v||masks[j][i]),j+1);}}
  visit([],inner,0);rows.push({fan:f,maxNonleaf:best,candidates:all.length,bad});if(bad)break;
 }return {n,possible:possible.length,first,rows,prime:G.q,primitive:G.z};}