function mass(mask, weights) {
  return weights.reduce((v,p,k)=>v+((mask&(1<<k)) ? p : 0),0);
}
function thresholdCover(left,right,g) {
  let best=Infinity;
  for(const t of [0,...left]) {
    const kept=left.reduce((a,p)=>a+(p>t ? p : 0),0);
    const needed=right.reduce((a,p)=>a+(t*p>g ? p : 0),0);
    best=Math.min(best,kept+needed);
  }
  return best;
}
function exactCover(left,right,edges,allowed) {
  const weights=[...left,...right];
  let best=Infinity;
  for(let bits=0;bits<1<<weights.length;bits++) {
    if(bits&~allowed)continue;
    if(edges.every(([i,j])=>bits&((1<<i)|(1<<(left.length+j)))))
      best=Math.min(best,mass(bits,weights));
  }
  return best;
}
function words(n) {
  if(n===0)return [[]];
  return words(n-1).flatMap(w=>[1,2,3,4].map(p=>[...w,p]));
}
function arithmetic() {
  let cases=0,positive=0;
  const all=[0,1,2,3].flatMap(words);
  for(const left of all)for(const right of all)for(let g=0;g<=16;g++) {
    const edges=[];
    for(let i=0;i<left.length;i++)for(let j=0;j<right.length;j++)
      if(left[i]*right[j]>g)edges.push([i,j]);
    const actual=exactCover(left,right,edges,(1<<(left.length+right.length))-1);
    const closed=thresholdCover(left,right,g);
    if(actual!==closed)throw Error("threshold formula");
    cases++; if(actual)positive++;
  }
  return {cases,positive};
}
function geometric(A,B,mask) {
  const n=A+B,faceId=new Map(),faces=[],clauses=[];
  const edge=(i,j)=>(mask&(1<<(i*B+j-A)))!==0;
  function face(x,y,z) {
    const bits=(1<<x)|(1<<y)|(1<<z);
    if(!faceId.has(bits)){faceId.set(bits,faces.length);faces.push([x,y,z]);}
    return 1<<faceId.get(bits);
  }
  for(let a=0;a<A;a++)for(let b=a+1;b<A;b++)
    for(let i=A;i<n;i++)for(let j=i+1;j<n;j++) {
      if(edge(a,i)===edge(a,j)||edge(a,i)===edge(b,i)||edge(a,j)===edge(b,j))continue;
      clauses.push(face(a,b,i)|face(a,b,j)|face(a,i,j)|face(b,i,j));
    }
  const covers=new Set();
  function visit(bits) {
    const clause=clauses.find(k=>(k&bits)===0);
    if(clause===undefined) {
      for(let rest=bits;rest;rest&=rest-1)
        if(clauses.every(k=>k&(bits^(rest&-rest))))return;
      covers.add(bits);return;
    }
    for(let rest=clause;rest;rest&=rest-1)visit(bits|(rest&-rest));
  }
  visit(0);
  const pairs=[];
  for(const [f,e,g,h] of [[0,A,A,n],[A,n,0,A]])
    for(let a=f;a<e;a++)for(let b=a+1;b<e;b++) {
      const left=[],right=[];
      for(let k=g;k<h;k++) {
        const ak=f===0?edge(a,k):!edge(k,a),bk=f===0?edge(b,k):!edge(k,b);
        if(ak&&!bk)left.push(k);
        if(bk&&!ak)right.push(k);
      }
      pairs.push([a,b,left,right]);
    }
  return {n,faces,covers,pairs};
}
function globalAudit() {
  let diagrams=0,covers=0,assignments=0,positiveSimple=0,positiveEnhanced=0,strictlyBetter=0;
  for(const [A,B] of [[2,2],[2,3],[3,2],[3,3]])for(let mask=0;mask<1<<(A*B);mask++) {
    const {n,faces,covers:family,pairs}=geometric(A,B,mask);
    diagrams++;covers+=family.size;
    for(const chosen of family)for(let seed=0;seed<5;seed++) {
      const p=Array.from({length:n},(_,i)=>1+((7*i*i+(2*seed+3)*i+seed*seed+mask)%11));
      const g=p.map(()=>0),marg=p.map(()=>0);let M=0,total=0,plain=0;
      faces.forEach(([a,b,c],k)=>{
        if(!(chosen&(1<<k)))return;
        g[a]+=p[b]*p[c];g[b]+=p[a]*p[c];g[c]+=p[a]*p[b];
        M+=p[a]*p[b]*p[c];
      });
      const feasible=(a,b,c)=>p[b]*p[c]<=g[a]&&p[a]*p[c]<=g[b]&&p[a]*p[b]<=g[c];
      for(const [a,b,L,R] of pairs) {
        const lp=L.map(k=>p[k]),rp=R.map(k=>p[k]);
        const simple=thresholdCover(lp,rp,Math.max(g[a],g[b]));
        const edges=[];
        for(let i=0;i<L.length;i++)for(let j=0;j<R.length;j++)
          if(!feasible(a,L[i],R[j])&&!feasible(b,L[i],R[j]))edges.push([i,j]);
        const allowed=[...L,...R].reduce((s,k,j)=>s+(feasible(a,b,k)?1<<j:0),0);
        const strong=exactCover(lp,rp,edges,allowed);
        if(simple>strong||!Number.isFinite(strong))throw Error("invalid local projection");
        plain+=p[a]*p[b]*simple;
        total+=p[a]*p[b]*strong;
        marg[a]+=p[b]*strong;marg[b]+=p[a]*strong;
      }
      if(total>M||marg.some((v,i)=>v>g[i]))throw Error("duplicate face charge");
      assignments++;if(plain)positiveSimple++;if(total)positiveEnhanced++;
      if(total>plain)strictlyBetter++;
    }
  }
  return {diagrams,minimalCovers:covers,weightAssignments:assignments,positiveSimple,positiveEnhanced,strictlyBetter};
}
console.log(JSON.stringify({arithmetic:arithmetic(),geometry:globalAudit()},null,2));
