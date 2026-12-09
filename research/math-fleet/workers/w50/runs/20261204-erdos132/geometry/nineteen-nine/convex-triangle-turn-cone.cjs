'use strict';
const {impossible}=require('./positive-rank-cone.cjs');
/* Choose increasing lifts phi_ij of counterclockwise chord directions, i<j,
   with phi_01=0. For i<j<k the internal angles respectively have lifts
   phi_ik-phi_ij, pi+phi_ij-phi_jk, phi_jk-phi_ik. All remaining variables
   are strictly positive. Equality/ordering of exactly ranked side lengths
   transfers to equality/ordering of opposite angles, including congruent and
   two-side-matched triangles on different vertex sets. */
function turnRankCone(n,K=9,limit=35){
 const pairs=[],idx=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){idx[i][j]=pairs.length;pairs.push([i,j]);}
 const pi=pairs.length-1,N=pi+1,tri=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
  const a=idx[i][j],b=idx[i][k],c=idx[j][k];tri.push({e:[c,b,a],A:[[b-1,a-1,0],[a-1,c-1,1],[c-1,b-1,0]]});}
 const hi=m=>32-Math.clz32(m),lo=m=>32-Math.clz32(m&-m),one=m=>(m&(m-1))===0;
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){const v=a%b;a=b;b=v;}return a;};
 const special=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let e=c+1;e<n;e++)special.push([idx[a][b],idx[a][c],idx[a][e],idx[b][c],idx[b][e],idx[c][e],(1<<a)|(1<<b)|(1<<c)|(1<<e)]);
 return (d,circles=[])=>{const eq=[],lt=[],seen=new Set(),types=new Map();let bad=false;
 function row(a,b,equal){const r=Array(N).fill(0);if(a[0]>=0)r[a[0]]++;if(a[1]>=0)r[a[1]]--;if(b[0]>=0)r[b[0]]--;if(b[1]>=0)r[b[1]]++;r[pi]+=a[2]-b[2];
  if(r.every(x=>!x)){if(!equal)bad=true;return;}
  if(equal&&r.find(x=>x)<0)for(let j=0;j<N;j++)r[j]=-r[j];
  const sig=(equal?'E':'S')+r.join(',');if(!seen.has(sig)){seen.add(sig);(equal?eq:lt).push(r);}}
 for(const {e,A}of tri){for(let i=0;i<3;i++)for(let j=0;j<i;j++){const x=d[e[i]],y=d[e[j]];if(one(x)&&x===y)row(A[i],A[j],true);else if(lo(x)>hi(y))row(A[i],A[j],false);else if(lo(y)>hi(x))row(A[j],A[i],false);}
  for(let i=0;i<3;i++){const x=d[e[(i+1)%3]],y=d[e[(i+2)%3]],z=d[e[i]];if(!one(x)||!one(y)||!one(z))continue;
   const a=Math.min(x,y),b=Math.max(x,y),key=a+','+b;let bucket=types.get(key);if(!bucket){bucket=new Map();types.set(key,bucket);}
   if(bucket.has(z))row(A[i],bucket.get(z),true);else bucket.set(z,A[i]);}}
 // Congruent opposite sides make a parallelogram; an equidistant pair of
 // observers gives perpendicular crossed diagonals. Four concyclic pins give
 // the inscribed-angle equalities for every chord.
 const eqDirect=(terms,t)=>{const r=Array(N).fill(0);for(const [e,c]of terms)if(e)r[e-1]+=c;r[pi]+=t;const k='E'+r.join(',');if(!seen.has(k)){seen.add(k);eq.push(r);}};
 const same=(a,b)=>one(d[a])&&d[a]===d[b];
 for(const [ab,ac,ae,bc,be,ce,mask] of special){
  if(same(ab,ce)&&same(ae,bc)){eqDirect([[ce,1],[ab,-1]],-1);eqDirect([[ae,1],[bc,-1]],0);}
  if(same(ab,ae)&&same(bc,ce)||same(ab,bc)&&same(ae,ce))eqDirect([[be,2],[ac,-2]],-1);
  if(circles.some(c=>(c&mask)===mask)){
   row([bc-1,ab-1,0],[ce-1,ae-1,0],true);
   row([ac-1,ab-1,0],[ce-1,be-1,0],true);
  }
 }
 for(const B of types.values()){const v=[...B].sort((a,b)=>a[0]-b[0]);for(let i=1;i<v.length;i++)row(v[i][1],v[i-1][1],false);}
 if(bad)return false;if(eq.length<3)return true;
 // Pivot in exact integers. Refuse larger intermediates, which can only retain branches.
 const pos=Array(N).fill(0);for(let j=0;j<N;j++){pos[j]=1;lt.push(pos.slice());pos[j]=0;}
 let m=0;const pivot=[];for(let j=0;j<N;j++){
  let p=-1;for(let i=m;i<eq.length;i++)if(eq[i][j]&&(p<0||Math.abs(eq[i][j])<Math.abs(eq[p][j])))p=i;if(p<0)continue;
  [eq[p],eq[m]]=[eq[m],eq[p]];const A=eq[m],v=A[j],s=Math.sign(v);let safe=true;
  function reduce(B){const w=B[j];if(!w)return B;const g=gcd(v,w),u=v/g,t=w/g,ans=B.map((x,k)=>s*(u*x-t*A[k]));
   if(ans.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>8000000)){safe=false;return B;}
   const f=ans.reduce(gcd,0);return f>1?ans.map(x=>x/f):ans;}
  for(let i=0;i<eq.length;i++)if(i!==m)eq[i]=reduce(eq[i]);for(let i=0;i<lt.length;i++)lt[i]=reduce(lt[i]);if(!safe)return true;
  m++;pivot.push(j);
 }
 if(m===N)return false;const keep=Array.from({length:N},(_,i)=>i).filter(i=>!pivot.includes(i)),rows=lt.map(r=>keep.map(i=>r[i]));
 if(rows.some(r=>r.every(x=>x<=0)))return false;return keep.length>26||!impossible(rows,keep.length,limit);
 };}
module.exports={turnRankCone};
