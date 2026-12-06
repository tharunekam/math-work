function clipOrbitPolytope(groups,edges,heavyVertices){
 const n=groups.length,all=Array.from({length:1<<11},(_,i)=>i).filter(m=>!edges.some(([a,b])=>(m>>a&1)&&(m>>b&1))),maximal=all.filter(m=>!all.some(k=>m!==k&&(m&k)===m));
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);const L=groups.map(s=>s.length).reduce((a,b)=>a*b/gcd(a,b),1);
 const cuts=groups.map((_,i)=>groups.map((_,j)=>Number(j===i)));const rem=[];
 for(const m of maximal){const q=groups.map(G=>2*L-5*L*G.filter(i=>m>>i&1).length/G.length);if(!rem.some(r=>r.join()==q.join()))rem.push(q)}
 const heavy=groups.map(G=>2*L*G.filter(i=>heavyVertices.includes(i)).length/G.length-L);rem.unshift(heavy);
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
 let vs=groups.map((_,i)=>({point:groups.map((_,j)=>Number(i===j)),tight:((1<<n)-1)^(1<<i)}));
 const trace=[];const rankMemo=new Map();
 function rank(mask){if(rankMemo.has(mask))return rankMemo.get(mask);const A=cuts.filter((_,i)=>mask>>i&1).map(q=>q.slice());let r=0;for(let j=0;j<n&&r<A.length;j++){let t=r;while(t<A.length&&!A[t][j])t++;if(t===A.length)continue;
 [A[r],A[t]]=[A[t],A[r]];for(let k=r+1;k<A.length;k++)if(A[k][j]){const a=A[k][j],b=A[r][j];const v=A[k].map((x,z)=>x*b-a*A[r][z]);if(v.some(x=>!Number.isSafeInteger(x)))throw Error("rank range");const g=v.reduce(gcd)||1;A[k]=v.map(x=>x/g)}r++}rankMemo.set(mask,r);return r;}
 while(rem.length){const chosen=rem.map((q,i)=>({i,q,pos:vs.filter(v=>dot(q,v.point)>0).length,neg:vs.filter(v=>dot(q,v.point)<0).length})).sort((a,b)=>a.pos*a.neg-b.pos*b.neg||a.i-b.i)[0];const [q]=rem.splice(chosen.i,1),k=cuts.length,bit=1<<k;const pos=[],neg=[],next=[];
 for(const v of vs){let z=dot(q,v.point);if(z>0){pos.push([v,z]);next.push(v)}else if(z<0)neg.push([v,z]);else next.push({point:v.point,tight:v.tight|bit})}
 const seen=new Map();let tested=0,edgesFound=0;for(const [x,a]of pos)for(const[y,b]of neg){const mask=x.tight&y.tight;if(pop(mask)<n-2)continue;tested++;if(rank(mask)!==n-2)continue;edgesFound++;
  const z=x.point.map((v,i)=>a*y.point[i]-b*v);if(z.some(x=>!Number.isSafeInteger(x)))throw Error("sourcing range");const g=z.reduce(gcd);const p=z.map(x=>x/g);if(seen.has(p.join()))throw Error("crossing edge duplicate");seen.set(p.join(),1);next.push({point:p,tight:mask|bit});}
 trace.push({row:q,before:vs.length,pos:pos.length,neg:neg.length,after:next.length,candidate_edges:tested,crossing_edges:edgesFound});cuts.push(q);vs=next;}
 vs.sort((a,b)=>a.point.join(',').localeCompare(b.point.join(',')));if(vs.some(v=>cuts.some((q,i)=>dot(v.point,q)<0||(dot(v.point,q)===0)!==!!(v.tight&(1<<i)))))throw Error("tightness mismatch");return{groups,heavy_vertices:heavyVertices,points:vs.map(v=>v.point),cuts,trace};
}

function triangulateOrbitSection(poly,limit){
 const {points:P,cuts}=poly,n=P[0].length,dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),inc=cuts.map(r=>new Set(P.map((p,i)=>dot(p,r)===0?i:-1).filter(i=>i>=0)));
 const ranks=new Map();function rank(ids){const k=ids.join();if(ranks.has(k))return ranks.get(k);const rows=[],pivs=[];for(const id of ids){let v=P[id].map(BigInt);for(let j=0;j<rows.length;j++){const i=pivs[j],a=v[i],b=rows[j][i];if(a===0n)continue;v=v.map((x,k)=>b*x-a*rows[j][k]);const g=v.reduce((x,y)=>{while(y!==0n)[x,y]=[y,x%y];return x<0n?-x:x},0n)||1n;v=v.map(x=>x/g)}
 const c=v.findIndex(x=>x!==0n);if(c>=0){rows.push(v);pivs.push(c);if(rows.length===n)break}}ranks.set(k,rows.length);return rows.length}
 const memo=new Map();let maxFace=0;function walk(ids,d){const key=ids.join();if(memo.has(key))return memo.get(key);if(rank(ids)!==d+1)throw Error('inconsistent dimension');
 if(ids.length===d+1)return [ids];const faceSets=new Map();for(const row of inc){const f=ids.filter(i=>row.has(i));if(f.length>=d&&f.length<ids.length&&rank(f)===d)faceSets.set(f.join(','),f)}
 const facets=[...faceSets.values()];if(!facets.length)throw Error("no facets");const facetSets=facets.map(f=>new Set(f));let chosen=null,score=-1;for(const v of ids){const now=facetSets.reduce((s,f)=>s+Number(f.has(v))*f.size,0);if(now>score){score=now;chosen=v}}
 const simplices=[];for(const [i,f] of facets.entries())if(!facetSets[i].has(chosen)){for(const sub of walk(f,d-1))simplices.push([chosen,...sub]);if(simplices.length>limit)throw Error('face fan size above requested planning limit');}
 maxFace=Math.max(maxFace,simplices.length);memo.set(key,simplices);return simplices}
 const simplices=walk(P.map((p,i)=>i),n-1);return {simplices,distinct_subfaces:memo.size,rank_queries:ranks.size,max_face_simplices:maxFace};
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

function generate(){
  const groups=[[0,1],[2,4],[3],[7,9],[5,6],[8],[10]];
  const edges=[];
  for(let j=0;j<5;j++)edges.push([j,(j+1)%5],[5+j,(j+1)%5],[5+j,(j+4)%5],[5+j,10]);
  const geometry=clipOrbitPolytope(groups,edges,[0,1,7,9]);
  const {simplices}=triangulateOrbitSection(geometry,100000);
  const search=makeOrbitProofSearch(groups,edges,pairCandidates);
  const bank=[],index=new Map();
  function intern(half){
    const key=half.join(',');
    if(!index.has(key)){index.set(key,bank.length);bank.push(half);}
    return index.get(key);
  }
  const trees=simplices.map(s=>{
    const out=[];
    function visit(points,depth){
      if(depth>28)throw Error("unexpected depth during regeneration");
      const result=search.attempt(points);
      if(result.halves){out.push(result.halves.map(intern));return;}
      const [a,b]=result.edge;
      out.push(-1-groups.length*a-b);
      visit(points.map((x,i)=>i===b?result.midpoint:x),depth+1);
      visit(points.map((x,i)=>i===a?result.midpoint:x),depth+1);
    }
    visit(s.map(i=>geometry.points[i]),0);
    return out;
  });
  return {groups,vertices:geometry.points,simplices,half_bank:bank,trees};
}

console.log(JSON.stringify(generate()));
