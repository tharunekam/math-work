"use strict";
function regression(){
  "use strict";
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
  const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
  const div=(a,b)=>F(a[0]*b[1],a[1]*b[0]);
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
  const eq=(a,b)=>le(a,b)&&le(b,a);
  const zero=F(0),one=F(1),two=F(2);
  const sumF=a=>a.reduce(add,zero);
  const fac=n=>n===3?6:n===2?2:1;
  const choose2=n=>n*(n-1)/2;
  const distinct=a=>new Set(a).size===a.length;
  const key=a=>a.join(",");
  const comb=(n,k)=>{
    let out=[];
    function rec(a,l){if(a.length===k){out.push(a.slice());return}for(let i=l;i<n;i++)rec([...a,i],i+1)}
    rec([],0);return out
  };
  const allWords=(vals,k)=>{
    let a=[[]];for(let i=0;i<k;i++)a=a.flatMap(w=>vals.map(v=>[...w,v]));return a;
  };
  const isB3=a=>{
    const s=new Set();
    for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
      const t=a[i]+a[j]+a[k];if(s.has(t))return false;s.add(t)
    }
    return true
  };
  const mkRecords=k=>{
    let out=[];
    for(let h=1;h<=Math.min(3,k);h++)for(const ix of comb(k,h))for(let mask=0;mask<2**h;mask++){
      const signs=ix.map((_,j)=>(mask>>j&1)?1:-1);
      out.push({ix,signs})
    }
    return out
  };
  const tuple=(v,e)=>e.ix.map(i=>v[i]);
  const label=(v,e)=>v.reduce((s,x,j)=>s+x*e.signs[j],0);
  const factor=e=>{let a=e.signs.filter(s=>s===1).length;return fac(a)*fac(e.signs.length-a)};
  const rank=A=>{
    if(!A.some(r=>r.some(x=>x!==0)))return 0;
    const d=A[0].length;
    let rr=1;
    for(const I of comb(A.length,2))for(const J of comb(d,2)){
      if(A[I[0]][J[0]]*A[I[1]][J[1]]!==A[I[0]][J[1]]*A[I[1]][J[0]])rr=2
    }
    if(A.length>=3&&d>=3)for(const I of comb(A.length,3))for(const J of comb(d,3)){
      const [[a,b,c],[d,e,f],[g,h,i]]=I.map(r=>J.map(s=>A[r][s]));
      if(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)!==0)rr=3;
    }
    return rr;
  };
  const counts={B3Targets:0,ordinaryTripleSums:0,signedOrderedRecords:0,signedLabelChecks:0,parameterRecords:0,nonconstantLabelRecords:0,positiveFibreRecords:0,parameterHits:0,weightedScores:0,positiveScores:0,rankFibreChecks:0,rankTwoChecks:0,rankTwoSwappedHits:0,rigidPairs:0,rigidEqualityCases:0,adaptiveNodes:0,adaptiveTrajectories:0,adaptivePositiveTrajectories:0,adaptiveLikelihoodChecks:0,retrospectiveSelectionChecks:0,catalogueRecords:0,catalogueBounds:0,groupInequalities:0};
  const targets=[];
  for(let mask=1;mask<2**12;mask++){
    const a=Array.from({length:12},(_,i)=>i).filter(i=>mask>>i&1);
    if(!isB3(a))continue;
    targets.push(a);counts.B3Targets++;
    counts.ordinaryTripleSums+=a.length*(a.length+1)*(a.length+2)/6;
    for(let h=1;h<=3;h++)for(let aPos=0;aPos<=h;aPos++){
      const map=new Map();
      for(const vals of allWords(a,h)){
        const pp=vals.slice(0,aPos),nn=vals.slice(aPos);
        if(pp.some(x=>nn.includes(x)))continue;
        const l=pp.reduce((x,y)=>x+y,0)-nn.reduce((x,y)=>x+y,0);
        const canon=key(pp.slice().sort((x,y)=>x-y))+"|"+key(nn.slice().sort((x,y)=>x-y));
        const prev=map.get(l);
        if(prev){assert(prev.canon===canon,"signed multiset injection");prev.n++}
        else map.set(l,{canon,n:1});
        counts.signedOrderedRecords++;
      }
      for(const v of map.values()){assert(v.n<=fac(aPos)*fac(h-aPos),"ordered factorial cap");counts.signedLabelChecks++}
    }
  }
  const donor=Array.from({length:8},(_,i)=>4**i);
  assert(isB3(donor),"free base donor");
  const targetSet=[...targets.filter((_,i)=>i%11===0),[0,1,4],donor,donor.map(x=>x-256)];
  function stage(vectors,records,S){
    const st=new Set(S), k=records.length;
    const q=vectors.map(()=>zero),bs=[];
    for(const e of records){
      const labs=new Set(),fib=new Map(),hits=[];
      for(let z=0;z<vectors.length;z++){
        const v=tuple(vectors[z],e);if(!distinct(v))continue;
        labs.add(label(v,e));const ky=key(v);fib.set(ky,(fib.get(ky)||0)+1);
        if(v.every(x=>st.has(x)))hits.push(z)
      }
      const L=Math.max(1,labs.size), M=Math.max(1,...fib.values());
      const B=factor(e)*L*M;
      assert(hits.length<=B,"parameter hit cap");
      bs.push(B);counts.parameterRecords++;counts.parameterHits+=hits.length;
      if(L>1)counts.nonconstantLabelRecords++;
      if(M>1)counts.positiveFibreRecords++;
      for(const z of hits)q[z]=add(q[z],F(1,k*B));
    }
    assert(le(sumF(q),one),"conditional score mass");
    counts.weightedScores+=q.length;counts.positiveScores+=q.filter(x=>x[0]>0n).length;
    return {q,bs}
  }
  const affine=(Z,offs,V)=>Z.map(z=>offs.map((u,i)=>u+V[i].reduce((s,x,j)=>s+x*z[j],0)));
  const maps=[
    {Z:allWords([0,1,2,3],1),offs:[0,1,4,16],V:[[1],[1],[1],[1]]},
    {Z:allWords([0,1,2,3],1),offs:[0,2,4,8],V:[[1],[1],[-1],[-1]]},
    {Z:allWords([0,1,2,3],2),offs:[0,0,3],V:[[1,0],[0,1],[1,1]]},
    {Z:allWords([0,1,2],3),offs:[0,1,4,16],V:[[1,0,1],[0,1,-1],[1,1,0],[1,0,1]]},
    {Z:allWords([0,1,2],3).filter(z=>z.reduce((a,b)=>a+b,0)%2===0),offs:[1,3,4,9],V:[[1,1,0],[-1,0,1],[0,1,1],[1,1,0]]}
  ];
  for(const d of maps){
    const vec=affine(d.Z,d.offs,d.V);
    const records=mkRecords(d.offs.length);
    const R=1+Math.max(...d.Z.flat());
    for(const e of records){
      const vv=e.ix.map(i=>d.V[i]),s=rank(vv);
      const sv=vv[0].map((_,j)=>vv.reduce((x,v,i)=>x+v[j]*e.signs[i],0));
      const fs=new Map(),ls=new Set();
      for(const row of vec){
        const t=tuple(row,e);
        const ky=key(t);fs.set(ky,(fs.get(ky)||0)+1);ls.add(label(t,e))
      }
      for(const n of fs.values()){assert(n<=R**(d.Z[0].length-s),"rank fibre bound");counts.rankFibreChecks++}
      if(sv.every(x=>x===0)){
        assert(ls.size===1,"constant invariant");
        if(s===2)counts.rankTwoChecks++;
      }
    }
    for(const S of targetSet)stage(vec,records,S);
  }
  for(const S of targetSet.slice(0,40)){
    const vec=Array.from({length:10},(_,z)=>[z%3,((z*z+1)%7),((z*5+1)%9),z%2?4:8]);
    stage(vec,mkRecords(4),S);
  }
  // Genuine rank-two (+,+,-) with both positive permutations in one target.
  const vv=affine(allWords([0,1,2],2),[0,0,3],[[1,0],[0,1],[1,1]]);
  const e={ix:[0,1,2],signs:[1,1,-1]};
  const hits=vv.filter(v=>distinct(v)&&v.every(x=>[0,1,4].includes(x)));
  assert(hits.length===2,"rank two sharp positive case");counts.rankTwoSwappedHits=hits.length;
  const qt=stage(vv,[e],[0,1,4]).q;assert(eq(sumF(qt),one),"rank two exact score");
  for(const S of targetSet)for(const P of [[0,1,4],[0,2,7,20],S]){
    if(P.length<2)continue;
    const shifts=new Set(S.flatMap(x=>P.map(y=>x-y)));
    let total=0;
    for(const z of shifts){const h=P.filter(x=>S.includes(x+z)).length;total+=choose2(h)}
    assert(total<=choose2(P.length),"rigid pair capacity");
    counts.rigidPairs+=shifts.size;
    if(total===choose2(P.length))counts.rigidEqualityCases++;
  }
  // Adaptive latent law; each block's template and support size depend on past.
  // Exact conditional product expectation and retrospective containment.
  for(const S of [[0,1,4],[0,1,4,16],[1,4,16,64],donor,...targets.filter(x=>x.length>=3).slice(0,12)]){
    function rec(hist,prod,prob,emitted){
      if(hist.length===3){
        counts.adaptiveTrajectories++;
        if(prod[0]>prob[0])counts.adaptivePositiveTrajectories++;
        // All choices in the target S at each stage; selected values globally distinct.
        const slots=emitted.flatMap((v,j)=>v.row.map((x,r)=>({x,j,r}))).filter(v=>S.includes(v.x));
        for(let mask=0;mask<2**slots.length;mask++){
          const sel=slots.filter((_,i)=>mask>>i&1);
          if(!distinct(sel.map(v=>v.x)))continue;
          for(let j=0;j<emitted.length;j++){
            const V=emitted[j],I=new Set(sel.filter(x=>x.j===j).map(x=>x.r));
            let sc=zero;
            for(let i=0;i<V.records.length;i++)if(V.records[i].ix.every(x=>I.has(x)))
              sc=add(sc,F(1,V.records.length*V.bs[i]));
            assert(le(sc,V.q),"retrospective score domination");counts.retrospectiveSelectionChecks++;
          }
        }
        return mul(prob,prod)
      }
      const h=hist.reduce((a,b)=>a+b,0);
      const R=3+(h%2), Z=Array.from({length:R},(_,i)=>i);
      const base=h%2===0?[0,1,4]:[h%3,4,16];
      const vec=Z.map(z=>base.map((u,i)=>u+(i===2&&h%2?-z:z)));
      const records=[{ix:[0,1],signs:[1,-1]},{ix:[0,1,2],signs:[1,1,-1]}];
      const {q,bs}=stage(vec,records,S);
      const weights=Z.map(z=>1+(z+h)%3),W=weights.reduce((a,b)=>a+b,0);
      let E=zero;counts.adaptiveNodes++;
      for(let z=0;z<R;z++){
        const p=F(weights[z],W);
        const mult=add(one,div(q[z],p));
        E=add(E,rec([...hist,z],mul(prod,mult),mul(prob,p),[...emitted,{row:vec[z],records,bs,q:q[z]}]));
      }
      const remain=3-hist.length;
      assert(le(E,mul(mul(prob,prod),F(2**remain))),"adaptive product bound");
      counts.adaptiveLikelihoodChecks++;return E
    }
    const exp=rec([],one,one,[]);assert(le(exp,F(8)),"root adaptive expectation");
  }
  // All distinct selected records from disjoint blocks: each label is globally unique by type.
  for(const S of [...targets.filter(x=>x.length>=3),donor])for(let step=1;step<=Math.min(4,S.length);step++){
    const groups=Array.from({length:step},(_,j)=>S.filter((_,i)=>i%step===j));
    const maps=new Map(),D=new Set();let N=0;
    for(const g of groups){
      N+=g.length;
      for(const e of mkRecords(g.length)){
        const t=tuple(g,e),a=e.signs.filter(x=>x===1).length,b=e.signs.length-a;
        const ty=a+","+b,l=label(t,e);
        if(!maps.has(ty))maps.set(ty,new Set());
        const labels=maps.get(ty);
        assert(!labels.has(l),"global signed catalogue injection");labels.add(l);counts.catalogueRecords++;
        if(a===1&&b===1&&e.signs[0]===-1)D.add(l);
      }
    }
    let r2=groups.reduce((a,g)=>a+g.length*g.length,0);
    assert(r2<=2*D.size+N,"catalogue per block");
    assert(N*N<=step*(2*D.size+N),"catalogue cauchy");
    counts.catalogueBounds+=2;
  }
  for(let a=0;a<=7;a++)for(let b=0;b<=7;b++)for(let c=0;c<=7;c++)for(let A=a;A<=8;A++)for(let B=b;B<=8;B++){
    const rs=[a,b,c],ks=[A,B,8],r=a+b+c,k=A+B+8,g=3;
    const pairs=rs.reduce((x,y)=>x+choose2(y),0),P=ks.reduce((x,y)=>x+choose2(y),0);
    assert(2*g*pairs>=r*r-r*g,"group convexity");
    if(r>=2*g){assert(4*g*pairs>=r*r,"rich group");assert(2*g*k*k*pairs>=r*r*P,"normalized score")}
    counts.groupInequalities++;
  }
  return counts;
}
console.log(JSON.stringify(regression(),null,2));
