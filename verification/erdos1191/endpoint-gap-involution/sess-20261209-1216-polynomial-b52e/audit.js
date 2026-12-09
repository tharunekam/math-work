// Finite sanity audit only; run with Node.js.
function audit(){
  const L=14, report={subsets:0,sidon:0,geometric_involutions:0,geometric_minimum_checks:0,remote_minimum_checks:0,band_neighbor_inequalities:0,closure_weight_inequalities:0,block_cauchy_inequalities:0,degenerate_bounds:0,midpoint_injections:0,flip_prefix_bounds:0};
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  for(let mask=0;mask<(1<<L);mask++){
    report.subsets++;const A=[];for(let i=0;i<L;i++)if(mask&(1<<i))A.push(i+1);
    const b=Array(L+1).fill(0);let sidon=true;
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
      const d=A[j]-A[i];if(b[d])sidon=false;else b[d]=A[i];
    }
    if(!sidon)continue;report.sidon++;
    const D=b.map((x,d)=>x?d:0).filter(Boolean);
    const F=t=>A.filter(x=>x<=t).length;
    const W=(N,x)=>x>0?Math.floor(Math.sqrt(Math.floor(N/x))):0;
    const geom=(d,h,K)=>{
      const x=b[d]||0,z=b[d+h]||0;if(!x||!z||d<=K||h<1||h>K)return false;
      const y=x+d,w=z+d+h;
      return Math.abs(z-x)>K&&Math.abs(w-y)>K&&x!==w&&y!==z;
    };
    const remote=(d,h)=>d>0&&(b[d]||0)>Math.max(...b.slice(0,h+1))&&(b[d+h]||0)>Math.max(...b.slice(0,h+1));
    const flip=(d,h)=>b[d]<b[d+h]?b[d+h]-b[d]:b[d]-b[d+h]-h;
    for(let K=1;K<=4;K++){
      const C=new Set();
      for(const d of D)for(let h=1;h<=K;h++){
        const g=geom(d,h,K),r=remote(d,h);
        if(!g&&!r)continue;
        const u=flip(d,h),m=Math.min(b[d],b[d+h]);
        assert(u>0&&b[u]>=m&&b[u+h]>=m,"minimum");
        if(g){
          assert(u!==d&&geom(u,h,K)&&flip(u,h)===d,"involution");
          report.geometric_involutions++;report.geometric_minimum_checks++;
        }
        if(r)report.remote_minimum_checks++;
        if(b[d]>=d&&b[d+h]>=d+h)for(const l of [d,d+h,u,u+h])C.add(l);
      }
      for(let N=1;N<=12;N++){
        for(let X=1;X<=14;X++){
          const closure=Array.from(C).filter(d=>d<=N&&b[d]<=X).reduce((s,d)=>s+W(N,b[d]),0);
          const charge=D.filter(d=>d<=b[d]&&b[d]<=X).reduce((s,d)=>s+W(N,b[d]),0);
          assert(closure<=8*K*charge,"closure");report.closure_weight_inequalities++;
          for(const Y of new Set([1,Math.ceil(X/2),X])){
            const band=D.filter(d=>d<=N&&Y<=b[d]&&b[d]<=X);
            const bad=band.filter(d=>D.some(e=>e!==d&&Math.abs(e-d)<=K&&b[e]<=X));
            const v=A.filter(a=>Y<=a&&a<=X).reduce((s,a)=>s+W(N,a),0);
            const lhs=bad.reduce((s,d)=>s+W(N,b[d]),0);
            assert(lhs<=2*K*F(X)*v+2*K*F(N+K+X)*W(N,Y),"neighbor");report.band_neighbor_inequalities++;
            if(K>N)continue;
            const q=Math.ceil(N/K), m=band.length;
            let E=0,G=0,small=0,close=0,sharedL=0,sharedU=0,cross=0;
            const mids=new Set(), images=[];
            for(const d of band)for(const e of band)if(e>d&&e-d<=K){
              E++;const h=e-d,x=b[d],z=b[e],y=x+d,w=z+e;
              if(geom(d,h,K)){G++;images.push([h,flip(d,h)]);continue}
              if(d<=K)small++;
              else if(x===z)sharedL++;
              else if(y===w)sharedU++;
              else if(Math.abs(z-x)<=K||Math.abs(w-y)<=K)close++;
              else if(x===w||y===z){
                cross++;const key=`${h}:${x===w?"fall":"rise"}:${x===w?x:y}`;
                assert(!mids.has(key),"fixed midpoint");mids.add(key);report.midpoint_injections++;
              }else throw Error("unclassified degeneracy");
            }
            assert(2*E*q>=m*m-m*q,"block");report.block_cauchy_inequalities++;
            assert(E-G===small+close+sharedL+sharedU+cross&&small<=K*K&&close<=16*K*K&&sharedL<=K*F(X)&&sharedU<=K*F(X+N)&&cross<=2*K*F(X+N),"degeneracy");
            assert(2*q*(G+17*K*K+4*K*F(X+N))>=m*m-m*q,"combined");
            report.degenerate_bounds++;
            for(const R of [1,Math.ceil(N/2),N]){
              assert(images.filter(([,u])=>u<=R).length<=K*R,"prefix");report.flip_prefix_bounds++;
            }
          }
        }
      }
    }
  }
  return report;
}
console.log(JSON.stringify(audit(),null,2));
