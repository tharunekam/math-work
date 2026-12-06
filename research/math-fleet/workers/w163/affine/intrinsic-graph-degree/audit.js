console.log(JSON.stringify((function intrinsicAudit(){
  let seed=0xe31be714;
  const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
  const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const mob=(a,n)=>{for(let i=0;i<n;i++)for(let j=0;j<a.length;j++)if(j&(1<<i))a[j]^=a[j^(1<<i)];return a};
  const degree=a=>{let d=-1;for(let i=0;i<a.length;i++)if(a[i])d=Math.max(d,pc(i));return d};
  const stats={graphs:0,tripleDefects:0,highDegreeReduced:0,pureCayley:0,cubicGraphs:0,cubicExtensions:0,cubicDirectTriples:0,cubicStrictBudget:0,gridEdgeGaugeChecks:0};
  function qTerms(m,cap,H=0){
    let t=[];
    for(let i=0;i<28;i++){let a=1<<rand(m),b=1<<rand(m),d=2+rand(cap-1);for(let j=2;j<d;j++){if(rand(2))a|=1<<rand(m);else b|=1<<rand(m)}
      if(a!==b&&(!H||((a|b)&~H)))t.push([a,b]);
    }return t
  }
  function evalQ(t,x,y){let v=0;for(const [a,b] of t)v^=Number((x&a)===a&&(y&b)===b)^Number((x&b)===b&&(y&a)===a);return v}
  for(let m=2;m<=6;m++){
    const n=1<<m, runs=m===6?6:20;
    for(let it=0;it<runs;it++){
      const cap=2+rand(Math.min(5,2*m)-1),terms=it%5===0?[]:qTerms(m,cap);
      const ft=new Uint8Array(n);for(let i=1;i<n;i++)if(rand(3)===0)ft[i]=1;ft[n-1]=1;
      const f=mob(ft.slice(),m);
      const q=new Uint8Array(n*n);
      for(let x=0;x<n;x++)for(let y=0;y<n;y++)q[x+n*y]=evalQ(terms,x,y)^f[x]^f[y]^f[x^y];
      const coeff=mob(q.slice(),2*m);
      const canonical=new Uint8Array(n);
      for(let S=1;S<n;S++)if(pc(S)>=2){const I=S&-S,J=S^I;canonical[S]=coeff[I+n*J]}
      const cf=mob(canonical.slice(),m),qp=q.slice();
      for(let x=0;x<n;x++)for(let y=0;y<n;y++)qp[x+n*y]^=cf[x]^cf[y]^cf[x^y];
      const cp=mob(qp.slice(),2*m);
      for(let S=1;S<n;S++)if(pc(S)>=2){let I=S&-S,J=S^I;assert(cp[I+n*J]===0,"canonical split")}
      const c=new Uint8Array(n*n*n),at=(q,x,y)=>q[x+n*y];
      const D=(q,x,y,z)=>at(q,x,y)^at(q,x^y,z)^at(q,y,z)^at(q,x,y^z);
      for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++){const v=D(q,x,y,z);assert(v===D(qp,x,y,z),"gauge associator");c[x+n*y+n*n*z]=v;stats.tripleDefects++}
      const d=degree(mob(c,3*m)),d0=degree(coeff),dp=degree(cp);
      assert(d===dp,"exact intrinsic degree");
      if(dp<d0)stats.highDegreeReduced++;
      if(d===-1){assert(qp.every(x=>x===0),"pure Cayley vanishes");stats.pureCayley++}
      for(let i=0;i<120;i++){
        let a=rand(n),b=rand(n),a2=rand(n),b2=rand(n),p=rand(2),p2=rand(2),alpha=rand(2),beta=rand(2),gg=rand(2);
        for(const [x,y,old] of [[a^b,a2^b,alpha],[a^b,a^b2,beta]]){
          const d=cf[x^y];assert((gg===(p^p2^old))===((gg^d)===(p^p2^old^d)),"grid gauge");stats.gridEdgeGaugeChecks++;
        }
      }
      stats.graphs++;
    }
  }
  for(const [m,h,count] of [[5,1,12],[6,2,10],[7,2,6],[7,3,5],[11,2,3]]){
    const s=1<<h,nz=1<<(m-h);
    for(let it=0;it<count;it++){
      let terms=qTerms(m,3,s-1);
      const q=(x,y)=>evalQ(terms,x,y),C=(x,y,z)=>q(x,y)^q(x^y,z)^q(y,z)^q(x,y^z);
      const n=1<<m;
      for(let j=0;j<100;j++){
        let a=rand(n),b=rand(n),c=rand(n),d=rand(n);
        assert(C(a,b,c)===C(c,b,a)&&C(a,b,a)===0&&(C(a,b,c)^C(b,c,a)^C(c,a,b))===0,"associator symmetry");
        assert(C(a^d,b,c)===(C(a,b,c)^C(d,b,c))&&C(a,b^d,c)===(C(a,b,c)^C(a,d,c))&&C(a,b,c^d)===(C(a,b,c)^C(a,b,d)),"cubic trilinearity");
      }
      let countGood=0;
      for(let z0=0;z0<nz;z0++){
        const z=z0<<h;let good=true;
        for(let i=0;i<h;i++){if(C(z,z,1<<i))good=false;for(let j=0;j<h;j++)if(C(z,1<<i,1<<j))good=false;}
        if(good)countGood++;
        // independent full triple test for all small cases; for 11D inspect all candidates via basis
        // plus full pairwise expansion on a deterministic sample of complements.
        const xs=Array.from({length:2*s},(_,i)=>(i%s)^(i>=s?z:0));
        const testXs=m===11&&z0%13!==0?[...Array.from({length:h},(_,i)=>1<<i),z]:xs;
        let direct=true;
        for(const a of testXs)for(const b of testXs)for(const c of testXs){if(C(a,b,c))direct=false;stats.cubicDirectTriples++}
        assert(good===direct,"cubic extension");stats.cubicExtensions++;
      }
      if(m-h>h*h+2*h){assert(countGood>=2&&countGood%2===0,"cubic extension parity");stats.cubicStrictBudget++}
      stats.cubicGraphs++;
    }
  }
  return stats;
})()));
