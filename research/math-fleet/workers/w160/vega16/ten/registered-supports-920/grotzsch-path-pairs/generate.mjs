import fs from 'node:fs';

function computeHeavyOrbitGeometry(groups,edges){
 const all=Array.from({length:1<<11},(_,i)=>i).filter(m=>!edges.some(([a,b])=>(m>>a&1)&&(m>>b&1)));
 const maximal=all.filter(m=>!all.some(n=>m!==n&&(m&n)===m));
 const inequalities=groups.map((_,i)=>groups.map((_,j)=>Number(i===j)));inequalities.push([1,-1,1,-1,-1]);for(const m of maximal){const coeff=groups.map(G=>12-30*G.filter(v=>(m>>v)&1).length/G.length);if(!inequalities.some(x=>x.every((v,j)=>v===coeff[j])))inequalities.push(coeff)}
 function det(A){if(!A.length)return 1;let d=0;for(let j=0;j<A.length;j++){const f=A[0][j];if(f)d+=(j%2?-1:1)*f*det(A.slice(1).map(row=>row.filter((_,k)=>k!==j)))}if(!Number.isSafeInteger(d))throw Error('determinant overflow');return d;}
 const choose=(n,k)=>{const out=[];function go(a,j){if(a.length===k){out.push(a);return}for(let i=j;i<=n-k+a.length;i++)go([...a,i],i+1)}go([],0);return out};
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),points=new Map();
 for(const ids of choose(inequalities.length,4)){const A=ids.map(i=>inequalities[i]),v=groups.map((_,j)=>(j%2?-1:1)*det(A.map(row=>row.filter((_,k)=>k!==j))));if(v.every(x=>x===0))continue;
 if(v.reduce((a,b)=>a+b)<0)for(let j=0;j<v.length;j++)v[j]=-v[j];if(v.some(x=>x<0))continue;const g=v.reduce(gcd);for(let j=0;j<v.length;j++)v[j]/=g;
 if(inequalities.every(row=>row.reduce((a,b,i)=>a+b*v[i],0)>=0))points.set(v.join(','),v);
 }
 const P=[...points.values()].sort((a,b)=>a.join(',').localeCompare(b.join(',')));
 const incident=inequalities.map(row=>new Set(P.map((p,i)=>row.reduce((a,b,j)=>a+b*p[j],0)===0?i:-1).filter(i=>i>=0)));
 const memo=new Map();function rank(ids){if(!ids.length)return 0;const A=ids.map(i=>P[i].slice());let r=0;for(let c=0;c<5;c++){let row=r;while(row<A.length&&A[row][c]===0)row++;if(row===A.length)continue;[A[r],A[row]]=[A[row],A[r]];
 for(let i=r+1;i<A.length;i++){const u=A[i][c],d=A[r][c];if(u===0)continue;const v=A[i].map((a,j)=>a*d-u*A[r][j]);if(!v.every(Number.isSafeInteger))throw Error('rank overflow');const g=v.reduce(gcd)||1;A[i]=v.map(x=>x/g)}r++;}return r}
 function fan(ids,dim){const k=ids.join(',');if(memo.has(k))return memo.get(k);if(rank(ids)!==dim+1)throw Error('wrong dimension');
 if(ids.length===dim+1)return [ids];const apex=ids[0],facets=new Map();for(const tight of incident){if(tight.has(apex))continue;const f=ids.filter(i=>tight.has(i));if(f.length>=dim&&rank(f)===dim)facets.set(f.join(','),f)}
 const children=[...facets.values()].flatMap(f=>fan(f,dim-1).map(x=>[apex,...x]));if(!children.length)throw Error('no covering facets');memo.set(k,children);return children;}
 const simplices=fan(P.map((_,i)=>i),4);return {facet_rows:inequalities,points:P,simplices};
}

function pairCandidates(weights,E){
 const W=weights.reduce((a,b)=>a+b),p=weights.map((x,i)=>x>0?i:-1).filter(i=>i>=0),M=1<<p.length,unique=new Map(),Wp=2*W*W;
 for(let m=0;m<M;m++){const x=Array(weights.length).fill(0);let sm=0;for(const [i,v]of p.entries())if(m>>i&1){x[v]=2*weights[v];sm+=x[v]}const r=W-sm;if(r<0)continue;
 for(const [i,v]of p.entries())if(!(m>>i&1)&&r<=2*weights[v]){x[v]=r;const key=x.join();if(!unique.has(key)){const y=weights.map((a,i)=>2*a-x[i]);const q=E.reduce((a,[i,j])=>a+x[i]*x[j]+y[i]*y[j],0);if(25*q<=2*Wp)unique.set(key,{x:x.slice(),y,q})}x[v]=0}}
 return [...unique.values()].sort((a,b)=>a.q-b.q);
}

function makeOrbitProofSearch(groups,edges,extremeHalves){
 const pointCache=new Map(),dotCache=new Map(),pointKey=p=>p.join(',');
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}
 function avg(a,b){const A=a.reduce((x,y)=>x+y),B=b.reduce((x,y)=>x+y),p=a.map((x,i)=>x*B+b[i]*A),g=p.reduce(gcd);return p.map(x=>x/g)}
 const neighbors=Array.from({length:11},(_,i)=>edges.flatMap(([u,v])=>u===i?[v]:v===i?[u]:[]));
 function lookup(p){const k=pointKey(p);if(!pointCache.has(k)){const w=Array(11).fill(0);for(const [i,G] of groups.entries())for(const u of G)w[u]=6*p[i]/G.length;
  const sum=w.reduce((a,b)=>a+b,0);if(!Number.isSafeInteger(sum)||w.some(x=>!Number.isInteger(x)))throw Error('weight scale');
  const candidates=extremeHalves(w,edges).map(h=>({x:h.x,y:h.y,q:h.q,dx:neighbors.map(N=>N.reduce((a,u)=>a+h.x[u],0)),dy:neighbors.map(N=>N.reduce((a,u)=>a+h.y[u],0))}));pointCache.set(k,{w,sum,candidates,key:k});}
 return pointCache.get(k)}
 function attempt(P){const corners=P.map(lookup);
  let calls=0;function fits(x,y,a,b){let v=0;for(let j=0;j<11;j++)v+=x.dx[j]*y.x[j]+x.dy[j]*y.y[j];return 25*v<=8*a.sum*b.sum}
  const found=Array(P.length);function choose(left){if(!left.length)return true;if(calls++>900)return false;
   left.sort((a,b)=>a.options.length-b.options.length);const [p,...rest]=left;if(!p.options.length)return false;
   for(const c of p.options){if(calls>900)return false;const next=[];let skip=false;
    for(const r of rest){const options=r.options.filter(v=>fits(c,v,corners[p.i],corners[r.i]));if(!options.length){skip=true;break}next.push({i:r.i,options})}
    if(!skip){found[p.i]=c;if(choose(next))return true}
   }return false}
  if(choose(corners.map((x,i)=>({i,options:x.candidates}))))return {halves:found.map(c=>c.x)};
  let best=-1,edge=[];for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){const a=P[i],b=P[j],A=a.reduce((x,y)=>x+y),B=b.reduce((x,y)=>x+y);let length=0;for(let k=0;k<a.length;k++)length+=(a[k]/A-b[k]/B)**2;
  if(length>best+1e-14){best=length;edge=[j,i]}}
  return {edge,midpoint:avg(P[edge[0]],P[edge[1]])};}
 return {attempt,uniquePoints:()=>pointCache.size};
}

const supplied=JSON.parse(fs.readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
const groups=supplied.groups,edges=[];for(let i=0;i<5;i++)edges.push([i,(i+1)%5],[5+i,(i+1)%5],[5+i,(i+4)%5],[5+i,10]);
const geometry=computeHeavyOrbitGeometry(groups,edges),engine=makeOrbitProofSearch(groups,edges,pairCandidates);
const proofs={};for(let i=geometry.simplices.length-1;i>=0;i--){const p=geometry.simplices[i].map(j=>geometry.points[j]);const witness=engine.attempt(p);if(!witness.halves)throw Error('Missing direct paired policy');proofs[i+':']=witness;}
const computed={groups,points:geometry.points,simplices:geometry.simplices,proofs};
if(JSON.stringify(supplied)!==JSON.stringify(computed))throw Error('Reproduction failed');
console.log('All eight simplices and 40 endpoint policies reproduce.');
