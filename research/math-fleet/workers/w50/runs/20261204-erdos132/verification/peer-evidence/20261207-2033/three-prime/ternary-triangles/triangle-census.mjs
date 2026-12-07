import {stage} from './cyclotomic.mjs';
export function triangleAudit(a){
 const G=stage(3,a),m=G.m,h=m/6,mod=t=>(t%m+m)%m,ray=(x,y)=>G.data(G.combined(x,y,-1)).ray;
 function triangle(P){for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(ray(P[i],P[j]))for(let k=0;k<j;k++)if(ray(P[i],P[k])&&ray(P[j],P[k]))return true;return false;}
 const allowed=S=>G.acceptable(S)&&!triangle(S), collars=[];
 for(let s=1;s<h;s++)if(s%4&&s%4!==h%4){let options=[];const base=[[],[0],[h],[s]];
 for(let k=-h;k<=h;k++)if(k%4){const w=mod(s+m/2+k),Y=[s,w],S=[...base,Y];if(!G.acceptable(S))continue;
 const interior=base.slice(0,3).filter(P=>ray(Y,P)).length,exterior=[];
 for(let t=-h;t<=h;t++)if(t%4){const v=mod(w+m/2+t);if(G.acceptable([...S,[s,w,v]]))exterior.push(t);}
 options.push({k,interior,exterior});}collars.push({s,options});}
 const free=[];
 for(let x=1;x<h;x++)for(let y=x+1;y<h;y++){const f=[0,x,y];if(new Set(f.map(t=>t%4)).size!==3||x>y-x)continue;
 const S=[[],...[0,x,y].map(t=>[t])];if(!allowed(S))continue;
 const all=[0,x,y].map(t=>{let T=[];for(let k=-h;k<=h;k++)if(k%4){const Y=[t,mod(t+m/2+k)];if(allowed([...S,Y]))T.push(Y);}return T;});
 let survivors=[];for(const P of all[0])for(const Q of all[1]){
 const pq=G.poly(P)===G.poly(Q)?[P]:[P,Q];if(!allowed([...S,...pq]))continue;
 for(const R of all[2]){const points=pq.some(v=>G.poly(v)===G.poly(R))?pq:[...pq,R];if(allowed([...S,...points]))survivors.push([P,Q,R]);}}
 free.push({f,choices:all.map(z=>z.length),survivors});}return {conductor:m,splitPrime:G.q,primitive:G.z,collars,free};
}