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
function deletionAudit(){
  let assignments=0,vertices=0,inactive=0,strictVariance=0,strictCoverage=0;
  let lossIdentity=0,globalInequalities=0;
  for(const [A,B] of [[2,2],[2,3],[3,2],[3,3]])for(let mask=0;mask<1<<(A*B);mask++){
    const {n,faces,covers}=geometric(A,B,mask);
    const vs=Array.from({length:n},(_,i)=>i);
    function goes(i,j){
      if((i<A)===(j<A))return false;
      if(i>=A)return !goes(j,i);
      return !!(mask&(1<<(i*B+j-A)));
    }
    const cycles=[];
    for(let a=0;a<A;a++)for(let b=a+1;b<A;b++)for(let i=A;i<n;i++)for(let j=i+1;j<n;j++)
      if(goes(a,i)!==goes(a,j)&&goes(b,i)!==goes(a,i)&&goes(b,j)!==goes(a,j))cycles.push([a,b,i,j]);
    for(const chosen of covers)for(let seed=0;seed<5;seed++){
      const t=4+seed*2,p=vs.map(i=>1+((7*i*i+(2*seed+3)*i+seed*seed+mask)%11));
      const sum=(ls,fn)=>ls.reduce((z,i)=>z+fn(i),0),prod=ls=>ls.reduce((z,i)=>z*p[i],1);
      const fs=faces.filter((_,i)=>chosen&(1<<i)),q=cycles.reduce((z,c)=>z+prod(c),0);
      const U=vs.map(v=>sum(vs.filter(w=>goes(v,w)),w=>p[w]));
      const r=U.map(x=>Math.max(0,t-x));
      const G=vs.map(v=>sum(fs.filter(c=>c.includes(v)),f=>prod(f.filter(i=>i!==v))));
      const m=sum(fs,prod),score=3*sum(vs,v=>p[v]*r[v]**2)+8*m;
      const completion=fs.map(f=>sum(cycles.filter(c=>f.every(v=>c.includes(v))),c=>p[c.find(i=>!f.includes(i))]));
      const loss=fs.map(()=>0);let weightedLoss=0,weightedScore=0,weightedQ=0;
      for(const v of vs) {
        const kept=vs.filter(i=>i!==v&&!goes(i,v)),cf=fs.filter(f=>f.every(i=>kept.includes(i)));
        const score2=3*sum(kept,i=>p[i]*Math.max(0,t-sum(kept.filter(j=>goes(i,j)),j=>p[j]))**2)+8*sum(cf,prod);
        const qv=sum(cycles.filter(c=>c.includes(v)),c=>prod(c.filter(i=>i!==v)));
        const inc=sum(fs.map((f,i)=>({f,i})).filter(x=>x.f.includes(v)),x=>prod(x.f.filter(i=>i!==v))*completion[x.i]);
        const opp=sum(fs.filter(f=>!f.includes(v)&&cycles.some(c=>c.includes(v)&&f.every(i=>c.includes(i)))),prod);
        const mLost=m-sum(cf,prod),extra=mLost-p[v]*G[v]-opp;
        if(qv>inc+opp||extra<0)throw Error("square or lost-face count");
        const I=vs.filter(i=>goes(i,v)),same=vs.filter(i=>(i<A)===(v<A)),side=sum(same,i=>p[i]);
        const delVariance=3*(p[v]*r[v]**2+sum(I,z=>p[z]*r[z]**2));
        const activeError=6*r[v]*sum(I,z=>p[z]*(side-U[z]));
        const bound=6*qv+activeError-delVariance-8*mLost;
        const unionBound=6*inc-8*p[v]*G[v]+activeError-delVariance-2*opp-8*extra;
        if(score2-score>bound||bound>unionBound)throw Error("deletion relaxation");
        for(let i=0;i<fs.length;i++)if(!cf.includes(fs[i]))loss[i]+=p[v];
        weightedLoss+=p[v]*mLost;weightedScore+=p[v]*(score2-score);weightedQ+=p[v]*qv;
        vertices++;if(!r[v])inactive++;if(score2-score<bound)strictVariance++;if(qv<inc+opp)strictCoverage++;
      }
      let exactLoss=0;
      for(let k=0;k<fs.length;k++){
        const f=fs[k],middle=f.find(i=>f.filter(j=>(j<A)===(i<A)).length===1);
        const source=f.find(i=>goes(i,middle));
        const coeff=U[middle]+p[source]+U[source]+completion[k];
        if(coeff!==loss[k])throw Error("face deletion coefficient");
        exactLoss+=prod(f)*coeff;lossIdentity++;
      }
      if(weightedLoss!==exactLoss||weightedQ!==4*q)throw Error("weighted counting");
      const advance=6*sum(vs,z=>p[z]*(sum(vs.filter(i=>(i<A)!==(z<A)),i=>p[i])-U[z])*
        sum(vs.filter(v=>goes(z,v)),v=>p[v]*r[v]));
      const deleted=3*sum(vs,z=>p[z]*r[z]**2*(p[z]+U[z]));
      if(weightedScore>24*q+advance-deleted-8*exactLoss)throw Error("global deletion inequality");
      globalInequalities++;assignments++;
    }
  }
  return {assignments,vertices,inactive,strictVariance,strictCoverage,lossIdentity,globalInequalities};
}
console.log(JSON.stringify(deletionAudit(),null,2));
