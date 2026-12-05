function verifyQuadraticResidues() {
  function prime(n) {
    for (let d=2; d*d<=n; d++) if (n%d===0) return false;
    return n>1;
  }
  const summary=[];
  for (let n=3; n<=25; n++) {
    const order=2*n;
    let p=order*Math.ceil(8000/order)+1;
    while (!prime(p)) p+=order;
    const mod=x=>((x%p)+p)%p;
    function pow(x,k) {
      let y=1;
      while(k>0) {if(k%2)y=y*x%p; x=x*x%p; k=Math.floor(k/2);}
      return y;
    }
    let z=1;
    while (++z<p) {
      if (pow(z,order)!==1) continue;
      let ok=true;
      for (let k=1;k<order;k++) if (order%k===0 && pow(z,k)===1) {ok=false;break;}
      if(ok)break;
    }
    if (z===p) throw Error("field lacks the root of order 2n");
    const cosine=e=>mod(pow(z,e%order)+pow(z,(order-e%order)%order));
    const square=new Map();
    for(let x=0;x<p;x++) square.set(x*x%p,x);
    let nonsquare=2;
    while (square.has(nonsquare)) nonsquare++;
    const inv2=(p+1)/2, invD=pow(nonsquare,p-2);
    // Each pair [x,y] denotes x+y*sqrt(nonsquare) in the quadratic field.
    for(let m=1;m<=n;m++) {
      if(n%m || n+m<5 || (m!==n && n>9)) continue;
      for (const phase of [0,1]) {
        const rec={n,m,phase,prime:p,primitive_root:z,quadratics:0,finite_roots:0,
          excluded_reductions:0,min_rare:null,failures:[]};
        for(const [a,b] of (n===m?[[n,n]]:[[n,m],[m,n]])) {
          const fixed=[], variable=[], crosses=new Map();
          for(let k=1;k<=Math.floor(a/2);k++) fixed.push([mod(2-cosine(2*k*n/a)),2*k===a?a/2:a]);
          for(let k=1;k<=Math.floor(b/2);k++) variable.push([mod(2-cosine(2*k*n/b)),2*k===b?b/2:b]);
          for(let j=0;j<n;j++) {
            const c=cosine(2*j+phase);
            crosses.set(c,(crosses.get(c)||0)+m);
          }
          for(const [u] of fixed) for(const [c] of crosses) {
            rec.quadratics++;
            const disc=mod(c*c-4*(1-u));
            const real=square.get(disc);
            const imaginary=real===undefined?square.get(disc*invD%p):0;
            if(imaginary===undefined)throw Error("square class mismatch");
            const distinct=new Set();
            for(const sign of [-1,1]) {
              const x=mod((c+sign*(real??0))*inv2), y=mod(sign*imaginary*inv2);
              if(distinct.has(x*p+y))continue;
              distinct.add(x*p+y);
              if(y===0&&(x===0||x===1||x===p-1)){rec.excluded_reductions++;continue;}
              rec.finite_roots++;
              const x2=mod(x*x+nonsquare*y*y), y2=mod(2*x*y);
              if(mod(x2-c*x+1-u)!==0||mod(y2-c*y)!==0)throw Error("false quadratic root");
              const freq=new Map();
              function add(r,s,w) {
                const key=mod(r)*p+mod(s);
                freq.set(key,(freq.get(key)||0)+w);
              }
              for(const [q,w] of fixed)add(q,0,w);
              for(const [q,w] of variable)add(q*x2,q*y2,w);
              for(const [h,w] of crosses)add(1+x2-h*x,y2-h*y,w);
              const total=[...freq.values()].reduce((v,w)=>v+w,0);
              if(total!==(n+m)*(n+m-1)/2)throw Error("unordered incidence mismatch");
              const rare=[...freq.values()].filter(w=>w<=n+m).length;
              rec.min_rare=Math.min(rec.min_rare??Infinity,rare);
              if(rare<2)rec.failures.push({a,b,u,c,x,y});
            }
          }
        }
        summary.push(rec);
      }
    }
  }
  return summary;
}

const results = verifyQuadraticResidues();
console.log(JSON.stringify(results, null, 2));
if (results.some(row => row.failures.length)) process.exitCode = 1;
