'use strict';
const {add,sub,sc,mul}=require('../centered-square/full-seed.js');
const det2=(a,b,c,d)=>sub(mul(a,d),mul(b,c));
function forbidden(f,sites,choice,eq){const coords=choice.map(i=>({x:sites[i].X,y:sites[i].Y,r:f.L[sites[i].r],i}));coords.push({x:[],y:[],r:[],i:-1});for(const a of [1,f.mixed?-1:2])coords.push({x:[2n*BigInt(a)*f.D],y:sc(f.C,2*a),r:[BigInt(a*a)*f.D],i:-2});for(const a of [1,2])coords.push({x:sc(f.C,2*a),y:sc(f.T,2*a),r:sc(f.T,a*a),i:-3});
 const diff=(a,b)=>[sub(a.x,b.x),sub(a.y,b.y),sub(a.r,b.r)],clause=rows=>rows.map(p=>p.i).filter(i=>i>=0);
 for(const c of coords){const reflections=[];for(let i=0;i<coords.length;i++)for(let j=0;j<i;j++){const a=coords[i],b=coords[j];if(a===c||b===c)continue;if(eq(sub(add(a.x,b.x),sc(c.x,2)))&&eq(sub(add(a.y,b.y),sc(c.y,2)))){reflections.push(a,b);if(reflections.length===4)return clause([c,...reflections]);}}}
for(let i=0;i<coords.length;i++)for(let j=0;j<i;j++){const a=coords[i],b=coords[j],u=diff(b,a),same=[a,b];for(let k=0;k<j;k++){const c=coords[k],v=diff(c,a);if(eq(det2(u[0],u[1],v[0],v[1])))same.push(c);if(same.length>=4)return clause(same);}}
 for(let i=0;i<coords.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const a=coords[i],b=coords[j],c=coords[k],u=diff(b,a),v=diff(c,a),nz=det2(u[0],u[1],v[0],v[1]);if(eq(nz))continue;
  const nx=det2(u[1],u[2],v[1],v[2]),ny=det2(u[2],u[0],v[2],v[0]),same=[a,b,c];for(let h=0;h<k;h++){const e=coords[h],w=diff(e,a),p=add(add(mul(nx,w[0]),mul(ny,w[1])),mul(nz,w[2]));if(eq(p))same.push(e);if(same.length>=5)return clause(same);}}
 return null;}
function clique(f,sites,adj,eq){const clauses=[],chosen=[],N=Array(8).fill(0);function visit(ids){if(chosen.length>=12)return chosen.slice();for(let j=0;j<ids.length&&chosen.length+ids.length-j>=12;j++){const i=ids[j],r=sites[i].r;if(N[r]>=f.cap[r])continue;chosen.push(i);N[r]++;const banned=clauses.some(c=>c.every(k=>chosen.includes(k))),pick=banned?null:visit(ids.slice(j+1).filter(k=>adj[k][i]));chosen.pop();N[r]--;if(pick)return pick;}return null;}
 for(;;){const found=visit(sites.map((_,i)=>i));if(!found)return false;const q=forbidden(f,sites,found,eq);if(q===null)return true;if(!q.length)return false;clauses.push(q);}}
module.exports={forbidden,clique};
