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
function softAudit() {
  let assignments=0,pairsTested=0,remainingProducts=0,positive=0,improvesThreshold=0;
  let positiveWhereThresholdZero=0,strongCoupled=0,strictCoupled=0;
  for(const [A,B] of [[2,2],[2,3],[3,2],[3,3]])for(let mask=0;mask<1<<(A*B);mask++) {
    const {n,faces,covers,pairs}=geometric(A,B,mask);
    for(const chosen of covers)for(let seed=0;seed<5;seed++) {
      const p=Array.from({length:n},(_,i)=>1+((7*i*i+(2*seed+3)*i+seed*seed+mask)%11));
      const g=p.map(()=>0),selected=faces.filter((_,k)=>chosen&(1<<k)),D=p.map(()=>0);
      for(const [a,b,c] of selected) {
        g[a]+=p[b]*p[c];g[b]+=p[a]*p[c];g[c]+=p[a]*p[b];
        for(const [v,x,y] of [[a,b,c],[b,a,c],[c,a,b]])
          if((v<A)===(x<A)||(v<A)===(y<A))D[v]+=p[x]*p[y];
      }
      for(const [a,b,I,J] of pairs) {
        pairsTested++;
        const labels=selected.filter(f=>f.includes(a)&&f.includes(b)).map(f=>f.find(i=>i!==a&&i!==b));
        const sum=L=>L.reduce((z,i)=>z+p[i],0),F=sum(labels),X=sum(I),Y=sum(J),T=Math.max(X,Y);
        const I0=I.filter(i=>!labels.includes(i)),J0=J.filter(j=>!labels.includes(j));
        const L=sum(I0),R=sum(J0),m=Math.min(p[a],p[b]);
        const onlyABB=g[a]-D[a]+g[b]-D[b],price0=g[a]+g[b]-(p[a]+p[b])*F;
        if(L*R>onlyABB||onlyABB>price0||X*Y-T*F>L*R)throw Error("uncovered mass");
        if(I0.some(i=>m*R>g[i])||J0.some(j=>m*L>g[j]))throw Error("opposite marginal");
        const forcedLabels=[...I.filter(i=>g[i]<m*Math.max(0,Y-F)),...J.filter(j=>g[j]<m*Math.max(0,X-F))];
        if(sum(forcedLabels)>F)throw Error("residual signature bound");
        const numerator=X*Y-g[a]-g[b],coeff=T-p[a]-p[b];
        if(numerator>coeff*F)throw Error("local soft bound");
        if(L*R)remainingProducts++;
        const hard=thresholdCover(I.map(i=>p[i]),J.map(i=>p[i]),Math.max(g[a],g[b]));
        if(numerator>0) {
          positive++;
          if(coeff<=0)throw Error("bad denominator");
          if(numerator>coeff*hard){improvesThreshold++;if(!hard)positiveWhereThresholdZero++;}
        }
        const coupled=X*Y-onlyABB;
        if(coupled>0){strongCoupled++;if(coupled>T*hard)strictCoupled++;}
        if(coupled>T*F)throw Error("coupled");
      }
      assignments++;
    }
  }
  return {assignments,pairsTested,remainingProducts,positive,improvesThreshold,positiveWhereThresholdZero,strongCoupled,strictCoupled};
}
console.log(JSON.stringify(softAudit(),null,2));
