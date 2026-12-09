'use strict';
const {impossible}=require('./positive-rank-cone.cjs');
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a;}
function scale(a){const d=a.reduce(gcd,0);return d>1?a.map(x=>x/d):a;}
function angleConsistency(n,edges,K=9){
 const id=Array.from({length:n},()=>Array(n).fill(-1));let o=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=o++;
 const ori=(a,b,c)=>c===a||c===b?0:((c-a+n)%n>(b-a+n)%n?1:-1),cross=(u,v)=>ori(...u,v[1])||-ori(...u,v[0]),base=edges[0];
 const D=[base,...edges.slice(1).map(v=>cross(base,v)>0?v:[v[1],v[0]]).sort((v,w)=>-cross(v,w))],N=D.length,trip=[];
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){const [a,b]=D[i],[c,d]=D[j],terms=new Map();
  for(const [e,h]of [[id[b][c],1],[id[a][d],1],[id[b][d],-1],[id[a][c],-1]])if(e>=0)terms.set(e,(terms.get(e)||0)+h);
  const A=Array.from({length:N},(_,k)=>+(i<=k&&k<j));trip.push({A,B:A.map(t=>1-t),terms:[...terms].filter(x=>x[1])});
 }
 return dom=>{const ang=[];for(const {A,B,terms}of trip){if(terms.some(([e])=>dom[e]&(dom[e]-1)))continue;
  const h=Array(K).fill(0);for(const [e,c]of terms){const r=32-Math.clz32(dom[e]);for(let k=0;k<r;k++)h[k]+=c;}ang.push([A,h],[B,h.map(x=>-x)]);}
  if(ang.length<6)return true;
  const eq=[],lt=[],known=new Set();for(let i=1;i<ang.length;i++)for(let j=0;j<i;j++){const [a,p]=ang[i],[b,q]=ang[j];let lo=false,hi=false;for(let k=0;k<K;k++){lo||=p[k]<q[k];hi||=p[k]>q[k];if(lo&&hi)break;}if(lo&&hi)continue;
   const t=a.map((v,k)=>(hi?-1:1)*(v-b[k]));if(t.every(x=>!x))continue;if(!lo&&!hi){const sig='e'+t.join(',');if(!known.has(sig)){known.add(sig);eq.push(t);}}
   else{if(t.every(x=>x>=0))continue;if(t.every(x=>x<=0))return false;const sig='s'+t.join(',');if(!known.has(sig)){known.add(sig);lt.push(t);}}
  }
  for(let i=0;i<N;i++)lt.push(Array.from({length:N},(_,j)=>+(i===j)));
  let r=0;const piv=[];for(let j=0;j<N;j++){const p=eq.findIndex((v,i)=>i>=r&&v[j]);if(p<0)continue;[eq[r],eq[p]]=[eq[p],eq[r]];const a=eq[r][j];
   function change(v){const b=v[j];if(!b)return v;const raw=v.map((x,k)=>Math.sign(a)*(a*x-b*eq[r][k]));if(raw.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>2**23))throw Error('angle equality size');return scale(raw);}
   for(let i=0;i<eq.length;i++)if(i!==r)eq[i]=change(eq[i]);for(let i=0;i<lt.length;i++)lt[i]=change(lt[i]);piv.push(j);r++;
  }
  if(r===N)return false;const F=Array.from({length:N},(_,j)=>j).filter(i=>!piv.includes(i));return !impossible(lt.map(v=>F.map(i=>v[i])),F.length,60);
 };
}
module.exports={angleConsistency};