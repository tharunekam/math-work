function generalAudit(){
  const Q=120,Q2=Q*Q;
  const out={weighted_checks:0,integral_weighted_checks:0,mixed_weighted_checks:0,odd_quarter_checks:0,odd_scalar_checks:0,sharp_quarter_contacts:0,m_values:30,max_length:62};
  function ensure(x,ctx){if(!x)throw Error(JSON.stringify(ctx));}
  function counts(xs){
    let f=new Map();
    for(let x of xs)f.set(x,(f.get(x)||0)+1);
    return [0,-Q].map(c=>xs.length-[...f].reduce((a,[x,v])=>a+Math.min(v,f.get(c-x)||0),0));
  }
  function path(x,n,c){let z=[x];for(let k=0;k<n-1;k++)z.push(-z[k]-((c+k)%2)*Q);return z;}
  function check(xs,h,kind,ms){
    const n=xs.length,I=xs.filter(x=>x%Q===0).length,[s,t]=counts(xs);
    const r=Math.min(h%Q,Q-h%Q),k=Math.min(4*r*r,4*(Q/2-r)**2);
    const E=4*xs.reduce((a,v)=>a+(Math.abs(v)-h)**2,0);
    for(const m of ms){
      const V3=2*m**3+m,U3=V3-3*m;
      const rhs=Q2*(3*m*m*n-U3*s-V3*t)+3*k*I;
      ensure(Number.isSafeInteger(rhs)&&Number.isSafeInteger(3*E)&&3*E>=rhs,[xs,h,m,E,rhs]);
      out.weighted_checks++;
      if(kind==="integral")out.integral_weighted_checks++;
      if(kind==="mixed")out.mixed_weighted_checks++;
      if(kind==="contact"){
        ensure(3*E===rhs,["contact",xs,h,m,E,rhs]);
        out.sharp_quarter_contacts++;
      }
    }
    if(kind==="integral"&&n%2===1){
      const meanNumer=xs.reduce((a,v)=>a+Math.abs(v),0);
      const centerTimesN=meanNumer;
      const hStar=Q*Math.floor(h/Q)+(h%Q<=Q/2?Q/4:3*Q/4);
      ensure(4*Math.abs(centerTimesN-n*hStar)>=Q,["quarter",xs,h]);
      out.odd_quarter_checks++;
      const x=n*Math.abs(h-hStar),y=Math.abs(centerTimesN-n*h);
      ensure((n*Q-4*x)**2<=(n*n-1)*Q2+16*y*y,["scalar",xs,h]);
      out.odd_scalar_checks++;
    }
  }
  const ms=[1,2,3,4,5,6,7,8,9,10,15,20,25,30];
  for(let r=0;r<=Q/2;r+=2){
    for(let n=1;n<=32;n++){
      for(let c of [0,1])for(let sign of [-1,1])for(let shift of [-3,0,3]){
        for(let orient of [-1,1]){
          const h=100*Q+orient*r;
          let xs=path(sign*(100+shift)*Q,n,c);
          check(xs,h,"integral",ms);
          let ys=path(-sign*(100-shift)*Q+Q/3,33-n,1-c);
          let zs=path(sign*(100+shift+1)*Q,Math.max(1,n-1),1-c);
          check(xs.concat(ys,zs),h,"mixed",ms);
        }
      }
    }
  }
  // Every m has one integral even path of each color attaining the new quarter support.
  for(let m=1;m<=30;m++){
    const h=100*Q+Q/4;
    for(let c of [0,1]){
      // Find a path whose mean is the closest integer or half integer to h.
      let z=null,dev=Infinity;
      for(let shift=-40;shift<=40;shift++){
        let p=path((100+shift)*Q,2*m,c);
        let sum=p.reduce((a,v)=>a+Math.abs(v),0);
        let dd=Math.abs(sum-p.length*h);
        if(dd<dev){dev=dd;z=p;}
      }
      ensure(dev===2*m*Q/4,["center",m,c,dev]);
      check(z,h,"contact",[m]);
    }
  }
  // Extreme singleton / long odd examples and all m, not only the sampled 14.
  for(let m=1;m<=30;m++)for(let n of [1,3,5,2*m-1,2*m,2*m+1,62]){
    for(let r of [0,1,29,30,31,59,60]){
      check(path(100*Q,n,0),100*Q+r,"integral",[m]);
      check(path(100*Q,n,1),100*Q-r,"integral",[m]);
    }
  }
  out.all_passed=true;
  return out;
}
const a=generalAudit(),b=generalAudit(); if(JSON.stringify(a)!==JSON.stringify(b))throw Error('nondeterministic output'); console.log(JSON.stringify(a,null,2));
