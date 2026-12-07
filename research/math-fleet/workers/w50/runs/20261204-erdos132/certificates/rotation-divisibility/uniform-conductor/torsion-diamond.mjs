function torsionDiamond() {
  const dimension=4,phase=[1,4,3,2];
  const values=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
  const unit=[{power:[0,0,0,0],sign:1}];
  const variable=i=>[{power:Array.from({length:dimension},(_,j)=>+(i===j)),sign:1}];
  const invVar=i=>variable(i).map(t=>({power:t.power.map(x=>-x),sign:1}));
  const times=(A,B)=>A.flatMap(a=>B.map(b=>({power:a.power.map((x,i)=>x+b.power[i]),sign:a.sign*b.sign})));
  const minus=A=>A.map(t=>({power:t.power,sign:-t.sign}));
  const V=unit.concat(variable(0));
  const R={'01':unit,'02':V,'03':times(V,invVar(0)),'12':times(V,invVar(1)),'13':times(V,invVar(2)),'23':times(V,invVar(3))};
  const rows=[],blocks=[],equations=[];
  const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0);
  const evaluate=t=>{
    const e=((dot(t.power,phase)%6)+6)%6;
    return values[e].map(x=>t.sign*x);
  };
  for(const [i,j] of [[1,2],[1,3],[2,3]]){
    const A=R['0'+i],B=R['0'+j],C=R[''+i+j];
    const terms=times(C,A).concat(minus(times(C,B)),minus(times(A,B)));
    const all=terms.map(evaluate);
    if(all.reduce((s,x)=>s+x[0],0)||all.reduce((s,x)=>s+x[1],0))throw Error('invalid reciprocal equation');
    equations.push({pair:[i,j],terms:terms.length});
    let remaining=terms.map((_,k)=>k);
    while(remaining.length){
      let best=null;
      for(let mask=1;mask<2**remaining.length;mask++){
        const chosen=remaining.filter((_,k)=>(mask>>k)&1);
        if(best&&chosen.length>=best.length)continue;
        const x=chosen.reduce((s,t)=>s+all[t][0],0),y=chosen.reduce((s,t)=>s+all[t][1],0);
        if(!x&&!y)best=chosen;
      }
      if(!best)throw Error('missing zero subsum');
      blocks.push({pair:[i,j],indices:best});
      for(const t of best.slice(1))rows.push(terms[t].power.map((x,j)=>x-terms[best[0]].power[j]));
      remaining=remaining.filter(v=>!best.includes(v));
    }
  }
  function determinant(M) {
    if(M.length===0)return 1;
    return M[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*determinant(M.slice(1).map(row=>row.filter((_,k)=>k!==j))),0);
  }
  let match=null;
  for(let a=0;a<rows.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
    const mat=[rows[a],rows[b],rows[c],rows[d]],det=determinant(mat);
    if(det&&(!match||Math.abs(det)<Math.abs(match.det)))match={det,mat};
  }
  if(!match)throw Error('torsion diamond failed full-rank test');
  return {n:4,D:2,phasesInSixths:phase,equations,blocks,rowCount:rows.length,fullRankMinor:match};
}

console.log(JSON.stringify(torsionDiamond(), null, 2));
