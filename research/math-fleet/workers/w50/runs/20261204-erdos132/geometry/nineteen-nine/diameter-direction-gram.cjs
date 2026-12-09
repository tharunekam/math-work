'use strict';
/* Three planar diameter displacement vectors have zero Gram determinant.
   For u=b-a and v=d-c, twice their scalar product equals the squares of
   |b-c| and |a-d| minus the squares of |b-d| and |a-c|. */
function diameterDirectionGram(n,edges,K=9){const id=Array.from({length:n},()=>Array(n).fill(-1));let off=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=off++;
 const forms=[],qidx=Array.from({length:edges.length},()=>[]),tri=[];for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){const [a,b]=edges[i],[c,d]=edges[j],v=new Map();for(const [e,t]of [[id[b][c],1],[id[a][d],1],[id[b][d],-1],[id[a][c],-1]])if(e>=0)v.set(e,(v.get(e)||0)+t);qidx[i][j]=forms.length;forms.push([...v].filter(x=>x[1]));}
 for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++)for(let k=j+1;k<edges.length;k++)tri.push([qidx[i][j],qidx[i][k],qidx[j][k]]);
 const cache=new Map();return dom=>{const vec=forms.map(row=>{if(row.some(([e])=>dom[e]&(dom[e]-1)))return null;const v=Array(K).fill(0);for(const [e,t]of row){const k=32-Math.clz32(dom[e]);for(let a=0;a<k;a++)v[a]+=t;}return v;});
 for(const [a,b,c]of tri){const U=vec[a],V=vec[b],W=vec[c];if(!U||!V||!W)continue;const tag=[U.join(','),V.join(','),W.join(',')].sort().join('|');let ok=cache.get(tag);
 if(ok===undefined){let pos=false,neg=false;const m=(i,j,k)=>8+2*U[i]*V[j]*W[k]-2*(U[j]*U[k]+V[j]*V[k]+W[j]*W[k]);
 outer:for(let i=0;i<K;i++)for(let j=i;j<K;j++)for(let k=j;k<K;k++){let z=m(i,j,k);if(i!==j)z+=m(j,i,k);if(k!==j)z+=m(i,k,j);if(i!==k){if(i===j||j===k)z+=m(k,j,i);else z+=m(j,k,i)+m(k,i,j)+m(k,j,i);}pos||=z>0;neg||=z<0;if(pos&&neg)break outer;}
 ok=pos===neg;if(cache.size<250000)cache.set(tag,ok);}if(!ok)return false;}return true;};}
module.exports={diameterDirectionGram};
