'use strict';
/* Set A to the least squared distance, H=L²-A, B=D²-L². If CA<H+B
   and dB<A+H, put u=CA/(H+B-CA), v=dB/(A+H-dB),
   Z=Cd(1+u)(1+v)-uv. Scale all squared gaps by Z. A becomes
   H((d+1)uv+du), B becomes H((C+1)uv+Cv), while each intermediate
   gap becomes Z times itself. Test the sign of the transformed cubic. */
function gapTest(K,C,d){const m=K-2,source=Array.from({length:K},(_,i)=>{const z=[];
 if(i===0||i===K-1){for(let j=0;j<m;j++)if(i===0)z.push([j,1,1,d+1],[j,1,0,d]);else z.push([j,1,1,C+1],[j,0,1,C]);}
 else z.push([i-1,0,0,C*d],[i-1,1,0,C*d],[i-1,0,1,C*d],[i-1,1,1,C*d-1]);return z;});
 const basis=[],mon=new Map();for(let i=0;i<m;i++)for(let j=i;j<m;j++)for(let k=j;k<m;k++)mon.set((i*m+j)*m+k,mon.size);
 for(let i=0;i<K;i++)for(let j=i;j<K;j++)for(let k=j;k<K;k++){const v=new Map();for(const x of source[i])for(const y of source[j])for(const z of source[k]){const a=Math.min(x[0],y[0],z[0]),c=Math.max(x[0],y[0],z[0]),b=x[0]+y[0]+z[0]-a-c;
 const h=16*mon.get((a*m+b)*m+c)+4*(x[1]+y[1]+z[1])+x[2]+y[2]+z[2];v.set(h,(v.get(h)||0)+x[3]*y[3]*z[3]);}basis.push([...v]);}
 const v=new Float64Array(16*mon.size),form=(a,b,c)=>Array.from({length:K},(_,i)=>+(a>i)+(b>i)-(c>i));
 return R=>{const X=form(R[0],R[0],0),Y=form(R[1],R[1],0),Z=form(R[2],R[2],0),U=form(R[0],R[1],R[3]),V=form(R[0],R[2],R[4]),W=form(R[1],R[2],R[5]);
 const M=(i,j,k)=>X[i]*Y[j]*Z[k]+2*U[i]*V[j]*W[k]-X[i]*W[j]*W[k]-Y[i]*V[j]*V[k]-Z[i]*U[j]*U[k];v.fill(0);let h=0;
 for(let i=0;i<K;i++)for(let j=i;j<K;j++)for(let k=j;k<K;k++,h++){let c=M(i,j,k);if(i!==j)c+=M(j,i,k);if(k!==j)c+=M(i,k,j);if(i!==k){if(i===j||j===k)c+=M(k,j,i);else c+=M(j,k,i)+M(k,i,j)+M(k,j,i);}if(c)for(const [p,t]of basis[h])v[p]+=c*t;}
 let pos=false,neg=false;for(const a of v){if(!Number.isSafeInteger(a))throw Error('coefficient bound');pos||=a>0;neg||=a<0;if(pos&&neg)return false;}return pos!==neg;};}
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],perms=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let e=0;e<4;e++)if(new Set([a,b,c,e]).size===4){const w=[a,b,c,e];perms.push(pairs.map(([i,j])=>pairs.findIndex(([p,q])=>p===Math.min(w[i],w[j])&&q===Math.max(w[i],w[j]))));}
function boundedQuartets(base,C,d){const table=base.slice(),known=new Map(),steps=new Map();let removed=0;
 for(let h=0;h<table.length;h++)if(table[h]){let t=h;const r=Array.from({length:6},()=>{const k=1+t%9;t=Math.floor(t/9);return k;});const pal=[...new Set([1,8,9,...r])].sort((a,b)=>a-b),K=pal.length,raw=r.map(x=>pal.indexOf(x)+1);let canon=1e8;
 for(const p of perms){let key=0;for(const i of p)key=10*key+raw[i];if(key<canon)canon=key;}const tag=1e6*K+canon;let bad=known.get(tag);if(bad===undefined){if(!steps.has(K))steps.set(K,gapTest(K,C,d));bad=steps.get(K)(raw);known.set(tag,bad);}if(bad){table[h]=0;removed++;}}
 return {table,removed,normalized:known.size};}
module.exports={gapTest,boundedQuartets};
