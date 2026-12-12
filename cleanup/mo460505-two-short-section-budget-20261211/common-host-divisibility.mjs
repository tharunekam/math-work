/* Exact necessary-relaxation and finite-field regression. Not a geometry search. */
function audit(){
  function assert(x){if(!x)throw Error("assertion failed")}
  const rows=[],kept=[];
  for(const a of [9,10]){
    const b=21-a;
    for(let q=81;q<=Math.min(87,9*a);q++){
      for(let ns=0;ns<=39;ns++)for(let nt=0;nt<=39;nt++){
        const U=120-q-ns-nt,Ds=3*ns-12*a+q,Dt=3*nt-12*b+q,e=87-q;
        if(U<0||Ds<0||Dt<0||Ds>2*ns||Dt>2*nt)continue;
        const Fs=Ds+e,Ft=Dt+e;
        assert(Fs%3===0&&Ft%3===0);
        const row={a,q,ns,nt,U,Ds,Dt,e,Fs,Ft};rows.push(row);
        let ok=false;
        for(let s1=0;s1<=ns;s1++){
          const s2=Ds-2*s1;
          if(s2<0||s1+s2>ns)continue;
          for(let t1=0;t1<=nt;t1++){
            const t2=Dt-2*t1;
            if(t2<0||t1+t2>nt)continue;
            const smallS=Fs<=6,smallT=Ft<=6;
            if(smallS&&smallT&&(Ds||Dt))continue;
            if(smallS&&(s1+2*s2>e||(a===9&&Ds)))continue;
            if(smallT&&t1+2*t2>e)continue;
            ok=true;
          }
        }
        if(ok)kept.push(row);
      }
    }
  }
  // Independently check the finite field facts behind the small-mass lemma.
  // Four projective points of F3^2 and four nonzero linear functionals modulo sign.
  const P=[[1,0],[0,1],[1,1],[1,2]],dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0)%3;
  let smallMassRows=0,divisibleRows=0;
  for(let a=0;a<=6;a++)for(let b=0;b<=6-a;b++)for(let c=0;c<=6-a-b;c++)for(let d=0;d<=6-a-b-c;d++){
    const m=[a,b,c,d],total=a+b+c+d;
    if(total%3!==0)continue;
    smallMassRows++;
    if(P.every(u=>P.reduce((s,v,i)=>s+(dot(u,v)!==0?m[i]:0),0)%3===0)){
      divisibleRows++;assert(m.every(x=>x%3===0));
    }
  }
  const R=[];
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
    const v=[a,b,c];if(dot(v,v)===2)R.push(v);
  }
  let orthogonalMatrixChecks=0;
  for(const u of R)for(const v of R)for(const w of R){
    orthogonalMatrixChecks++;assert(dot(u,v)!==0||dot(u,w)!==0||dot(v,w)!==0);
  }
  const summary=[9,10].flatMap(a=>Array.from({length:7},(_,i)=>81+i).map(q=>({a,q,before:rows.filter(x=>x.a===a&&x.q===q).length,after:kept.filter(x=>x.a===a&&x.q===q).length}))).filter(x=>x.before);
  assert(rows.length===336&&kept.length===293);
  assert(kept.filter(x=>x.q===87).every(x=>(x.ns===11||x.ns>=14)&&(x.nt===15||x.nt>=18)));
  return {before:rows.length,after:kept.length,excluded:rows.length-kept.length,summary,smallMassRows,divisibleRows,orthogonalMatrixChecks};
}
console.log(JSON.stringify(audit(),null,2));
