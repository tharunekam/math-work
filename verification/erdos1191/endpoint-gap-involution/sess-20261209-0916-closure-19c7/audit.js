// Run with node audit.js. Exhaustive finite sanity check only.
function audit() {
  const summary={maxMark:16,subsets:0,sidonSets:0,remoteExchangeChecks:0,closureCardinalityChecks:0,closureWeightChecks:0,superlinearLayerChecks:0,scaleWeightChecks:0,lowNeighborWeightChecks:0};
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  for(let mask=0;mask<1<<16;mask++){
    summary.subsets++;
    const A=[]; for(let x=1;x<=16;x++)if(mask&(1<<(x-1)))A.push(x);
    const b=Array(32).fill(0);let valid=true;
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
      let d=A[j]-A[i];if(b[d])valid=false;b[d]=A[i];
    }
    if(!valid)continue;
    summary.sidonSets++;
    const F=X=>A.filter(a=>a<=X).length;
    const w=(N,x)=>x?Math.floor(Math.sqrt(Math.floor(N/x))):0;
    const P=(N,H)=>b.slice(1,H+1).reduce((s,x)=>s+w(N,x),0);
    const choose2=x=>x*(x-1)/2;
    for(let K=1;K<=4;K++){
      let C=new Set();
      for(let h=1;h<=K;h++){
        let cutoff=Math.max(...b.slice(0,h+1));
        for(let d=1;d+h<=15;d++){
          let x=b[d],z=b[d+h];
          if(x<d||z<d+h||x<=cutoff||z<=cutoff)continue;
          let u=x<z?z-x:x-z-h;
          assert(u>0&&b[u]&&b[u+h],"missing cross label");
          assert(Math.min(b[d],b[d+h],b[u],b[u+h])===Math.min(x,z),"lower endpoint monotonicity");
          summary.remoteExchangeChecks++;
          for(const l of [d,d+h,u,u+h])C.add(l);
        }
      }
      for(let X=1;X<=16;X++){
        const B=b.reduce((s,x,d)=>s+(d>0&&x>=d&&x<=X?1:0),0);
        const c=[...C].filter(l=>b[l]<=X).length;
        assert(c<=8*K*B && B<=choose2(F(2*X)),"closure cardinality");
        summary.closureCardinalityChecks++;
      }
      for(let N=1;N<=24;N++){
        let superW=b.reduce((s,x,d)=>s+(d>0&&x>=d?w(N,x):0),0);
        let Cw=[...C].filter(l=>l<=N).reduce((s,l)=>s+w(N,b[l]),0);
        assert(Cw<=8*K*superW,"closure weight");
        summary.closureWeightChecks++;
        let upper=0,layer=0;
        for(let t=1;t*t<=N;t++){
          const X=Math.floor(N/(t*t));
          upper+=choose2(F(2*X));
          layer+=b.reduce((s,x,d)=>s+(d>0&&x>=d&&x<=X?1:0),0);
        }
        assert(superW===layer&&layer<=upper,"layer sum");
        summary.superlinearLayerChecks++;
        for(let X=1;X<=N;X++){
          let V=A.filter(x=>x<=X).reduce((s,x)=>s+w(N,x),0);
          let low=0;
          for(let d=1;d<=Math.min(N,15);d++){
            if(!(b[d]>0&&b[d]<=X))continue;
            let near=false;
            for(let h=1;h<=K;h++){
              if(d-h>0&&b[d-h]>0&&b[d-h]<=X)near=true;
              if(d+h<=15&&b[d+h]>0&&b[d+h]<=X)near=true;
            }
            if(near)low+=w(N,b[d]);
          }
          assert(low<=2*K*F(X)*V+2*F(N+K+X)*P(N,K),"low-low charging");
          summary.lowNeighborWeightChecks++;
        }
      }
    }
    for(let N=1;N<=24;N++)for(let H=1;H<=24;H++){
      let q=1;while(q*q*H<N)q++;
      assert(P(N,H)<=q*P(H,H)+(q-1)*H,"scale comparison");
      summary.scaleWeightChecks++;
    }
  }
  return summary;
}
console.log(JSON.stringify(audit(),null,2));
