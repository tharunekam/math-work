import {axisProfiles} from '../straight-cut/complete-search.mjs';
function perimeterDistances(S,L,B,A,ord,targets,axisProfile){
 const ids=new Map(L.map((k,i)=>[k,i])),seeds=targets.map(rows=>{const p=Array(L.length);for(const t of rows)p[ids.get(t[0])]=t;return p;});
 const table=new Map();function diff(i,x,y,w,h){let key=(((i*1024+x)*1024+y)*2)+(w-L[i]);if(table.has(key))return table.get(key);const d=new Uint16Array(8*seeds.length);
 for(let n=0;n<seeds.length;n++)for(let sym=0;sym<8;sym++){let X=sym&4?y:x,Y=sym&4?x:y,U=sym&4?h:w,V=sym&4?w:h;if(sym&1)X=S-X-U;if(sym&2)Y=S-Y-V;const p=seeds[n][i];d[8*n+sym]=Math.max(Math.abs(X-p[1]),Math.abs(Y-p[2]));}table.set(key,d);return d;}
 const stats=[],costs=[];for(const nr of ord){const Q=A[nr],separate=[];for(let a of[0,1]){const val=axisProfile(S,L,B,Q,a,100000,100000);if(val.tested!==val.total||val.matched!==val.kept.length)throw Error('truncated order');let best=new Uint16Array(8*seeds.length).fill(65535);
 for(const [left,right]of val.kept){let max=new Uint16Array(best.length);for(const [side,face]of [left,right].entries()){let z=0;for(const c of face){const i=c>>1,n=L[i]+c%2,t=2*L[i]+1-n,d=a?diff(i,z,side?S-n:0,t,n):diff(i,side?S-n:0,z,n,t);for(let j=0;j<max.length;j++)max[j]=Math.max(max[j],d[j]);z+=t;}}
 for(let j=0;j<best.length;j++)best[j]=Math.min(best[j],max[j]);}separate.push(best);}
 const bounds=Array.from(separate[0],(v,i)=>Math.max(v,separate[1][i]));costs.push([nr,bounds]);}
 return costs;}
export function scoreAll(input, targets){const A=[];for(const [ordinal,frame] of input.frames)A[ordinal]=frame;return perimeterDistances(376,input.labels,input.rootCodes,A,input.frames.map(row=>row[0]),targets.map(t=>t.tiles),axisProfiles);}
