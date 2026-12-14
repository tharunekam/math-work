function runAudit(){
  const L=48, L2=BigInt(L*L), abs=Math.abs;
  const cnt={multisets:0,paths:0,good_paths:0,bad_paths:0,lattice_debits:0,excess_bounds:0,integral_debits:0,strict_integral:0,trace_profiles:0,nonzero_trace_gap:0,odd_quarter_gaps:0,strict_trace_debits:0,algebraic_cubics:0,algebraic_mixed:0,algebraic_certified:0,graph_controls:0,irregular_graphs:0,graph_path_checks:0,graph_codegree_pairs:0,graph_trace_ledgers:0,nearest_band_controls:0,boundary_controls:0};
  function ck(x,msg){if(!x)throw Error(msg)}
  const dist=(x,m)=>{const r=((x%m)+m)%m;return Math.min(r,m-r)};
  const sq=x=>BigInt(x)*BigInt(x);
  let state=702355231;
  const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
  function multiset(x,h,tag){
    ck(x.every(y=>abs(y)>2*L),"retained");
    const n=x.length, buckets=new Map(), adj=x.map(()=>[]);
    x.forEach((v,i)=>{if(!buckets.has(v))buckets.set(v,[]);buckets.get(v).push(i)});
    let S=[];
    for(const shift of [-L,L]){
      let matched=0;
      for(const [v,li] of buckets){
        const w=shift-v;
        if(v>=w||!buckets.has(w))continue;
        const lj=buckets.get(w),m=Math.min(li.length,lj.length);
        for(let i=0;i<m;i++){adj[li[i]].push(lj[i]);adj[lj[i]].push(li[i]);}
        matched+=2*m;
      }
      S.push(n-matched);
    }
    let E=0n,H=0n,lat=0n,integral=0,allD=0n,seen=new Set(),paths=0;
    for(const v of x){let e=4n*sq(abs(v)-h);E+=e;H+=e>4n*L2?e-4n*L2:0n;lat+=4n*sq(dist(abs(v)-h,L/2));if(v%L===0)integral++;}
    for(let i=0;i<n;i++)if(!seen.has(i)){
      let q=[i];seen.add(i);
      for(let j=0;j<q.length;j++){for(const w of adj[q[j]])if(!seen.has(w)){seen.add(w);q.push(w);}}
      let k=q.length;paths++;cnt.paths++;
      const a=q.map(j=>x[j]).sort((a,b)=>abs(a)-abs(b));
      ck(q.reduce((s,j)=>s+adj[j].length,0)===2*(k-1),"path edges");
      for(let j=1;j<k;j++)ck(abs(a[j])-abs(a[j-1])===L&&a[j]*a[j-1]<0,"path magnitude");
      const ep=a.reduce((s,v)=>s+4n*sq(abs(v)-h),0n);
      const base=BigInt(k*(k*k-1)/3)*L2, z2=2*abs(a[0])+(k-1)*L-2*h;
      ck(ep===base+BigInt(k)*sq(z2),"exact path energy");
      const B=base-BigInt(6*k-10)*L2, D=ep-BigInt(6*k-10)*L2;ck(B>=0n&&D>=0n,"support");
      allD+=D;
      if(k===2||k===3)cnt.good_paths++;else{cnt.bad_paths++;ck(3n*ep<=10n*D,"bad energy");}
      const lattice=a.reduce((s,v)=>s+4n*sq(dist(abs(v)-h,L/2)),0n);
      ck(lattice<=BigInt(k)*sq(z2)&&lattice<=D,"path half lattice");
    }
    const D=E-BigInt(6*n-5*(S[0]+S[1]))*L2;
    ck(S[0]+S[1]===2*paths&&D===allD,"global support ledger");
    ck(lat<=D,"global half lattice");cnt.lattice_debits++;
    const I=4n*sq(dist(h,L/2))*BigInt(integral);
    ck(I<=D,"integral debit");cnt.integral_debits++;if(I>0n&&D>I)cnt.strict_integral++;
    const left=3n*H-10n*D;
    ck(left<=0n||left*left<=144n*L2*BigInt(n)*D,"global excess cap");cnt.excess_bounds++;
    cnt.multisets++;if(tag==="graph")cnt.graph_path_checks++;
    return {n,S,D,paths,H,E};
  }
  for(let j=0;j<6000;j++){
    const x=[];let h=(5+rnd(9))*L+rnd(L);
    for(let p=0;p<1+rnd(5);p++){
      const k=1+rnd(10),v=(3+rnd(9))*L+rnd(L),sgn=rnd(2)?1:-1,copy=1+rnd(3);
      for(let c=0;c<copy;c++)for(let a=0;a<k;a++)x.push(sgn*(a%2?-1:1)*(v+a*L));
    }
    multiset(x,h,"synthetic");
  }
  for(let h=6*L;h<8*L;h+=3){
    let x=[];
    for(let sg of [-1,1]){
      for(let i=0;i<7;i++)x.push(sg*(h-L/2),-sg*(h+L/2));
      for(let i=0;i<2;i++)x.push(sg*(h-L),-sg*h,sg*(h+L));
    }
    const r=multiset(x,h,"boundary");
    ck(r.n===40&&r.S[0]===18&&r.S[1]===18&&r.D===0n&&r.H===0n,"sharp boundary");
    cnt.boundary_controls++;
  }
  for(let j=0;j<15000;j++){
    let m=1+rnd(9),M=m+rnd(4),h=(4+rnd(10))*L+(j%2===0?L/4:rnd(L)),x=[];
    for(let i=0;i<m;i++)x.push((rnd(2)?-1:1)*((3+rnd(10))*L+rnd(L)));
    let s=x.reduce((a,b)=>a+b,0);x[m-1]+=(((-s)%L)+L)%L;
    ck(x.reduce((a,b)=>a+b,0)%L===0,"integer trace");
    let a=x.reduce((s,v)=>s+Math.sign(v),0),g=dist(2*a*h,L);
    const C=x.reduce((s,v)=>s+sq(dist(abs(v)-h,L/2)),0n);
    ck(sq(g)*BigInt(m)<=4n*BigInt(M*M)*C,"trace Cauchy debit");
    cnt.trace_profiles++;if(g>0)cnt.nonzero_trace_gap++;
    if(g>0&&sq(g)*BigInt(m)<4n*BigInt(M*M)*C)cnt.strict_trace_debits++;
    if(j%2===0&&abs(a)%2===1){ck(g===L/2,"odd quarter");cnt.odd_quarter_gaps++;}
  }
  // Certified root intervals of irreducible cubic (x-a)(x-b)(x-c)+1.
  // The integer references are distinct and separated by >=4, so there is
  // no integral root, and each root is isolated in its reference +/-1/4.
  const U=2**20, W=BigInt(L*U), scale=BigInt(U);
  for(let j=0;j<600;j++){
    let refs=[4+rnd(7),16+rnd(7),28+rnd(7)];
    if(j%3===0)refs[0]=-refs[0];
    if(j%3===1)refs[2]=-refs[2];
    refs.sort((a,b)=>a-b);
    ck(refs[1]-refs[0]>=4&&refs[2]-refs[1]>=4,"separated references");
    let sumLower=0n,a=0,h=5*L+L/4;
    const f=x=>refs.reduce((v,r)=>v*(x-BigInt(r)*scale),1n)+scale**3n;
    for(const r of refs){
      let lo=BigInt(r)*scale-scale/4n, hi=BigInt(r)*scale+scale/4n;
      ck(f(lo)*f(hi)<0n,"cubic sign change");
      while(hi-lo>1n){const mid=(lo+hi)>>1n;if(f(mid)*f(lo)<=0n)hi=mid;else lo=mid;}
      const l=lo<0n?-hi:lo,u=lo<0n?-lo:hi;a+=lo<0n?-1:1;
      const mid2=(l+u)*BigInt(L),shift=2n*BigInt(h)*scale, step=W;
      const z=mid2-shift,rr=((z%step)+step)%step,dd=rr<step-rr?rr:step-rr;
      // dd is distance in units 1/(2W) from the half-lattice;
      // subtract radius <= L/(2W), then square.
      const lb=dd>BigInt(L)?dd-BigInt(L):0n;
      sumLower+=lb*lb;
    }
    const g=BigInt(dist(2*a*h,L))*scale;
    // g/W is integer trace gap, root lower distances have unit 1/(2W).
    ck(g*g*3n<=9n*sumLower,"certified cubic trace debit");
    cnt.algebraic_cubics++;if(abs(a)<3)cnt.algebraic_mixed++;if(g>0n)cnt.algebraic_certified++;
  }
  function graph(parts){
    let A=[], spectrum=[],triangle=0;
    function v(){A.push([]);return A.length-1}
    function edge(a,b){A[a].push(b);A[b].push(a)}
    for(const [kind,m] of parts){
      if(kind==="star"){
        const c=v();for(let j=0;j<m*m;j++)edge(c,v());
        spectrum.push(m,-m,...Array(m*m-1).fill(0));
      }else if(kind==="windmill"){
        const t=m*(m-1)/2,c=v();for(let j=0;j<t;j++){let a=v(),b=v();edge(c,a);edge(c,b);edge(a,b);}
        spectrum.push(m,1-m,...Array(t-1).fill(1),...Array(t).fill(-1));triangle+=t;
      }else if(kind==="triangle"){
        const a=v(),b=v(),c=v();edge(a,b);edge(b,c);edge(c,a);triangle++;spectrum.push(2,-1,-1);
      }
    }
    const N=A.length,d=Math.min(...A.map(x=>x.length)),Delta=Math.max(...A.map(x=>x.length));
    const seen=new Set();for(const a of A)for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
      const k=Math.min(a[i],a[j])*N+Math.max(a[i],a[j]);ck(!seen.has(k),"graph C4");seen.add(k);cnt.graph_codegree_pairs++;
    }
    ck(spectrum.length===N,"spectrum size");
    const trace=k=>spectrum.reduce((s,x)=>s+BigInt(x)**BigInt(k),0n);
    ck(trace(1)===0n&&trace(2)===BigInt(A.reduce((s,x)=>s+x.length,0))&&trace(3)===BigInt(6*triangle),"trace 1 2 3");
    ck(trace(4)===BigInt(A.reduce((s,x)=>s+2*x.length*x.length-x.length,0)),"graph fourth");
    cnt.graph_trace_ledgers++;cnt.graph_controls++;if(d!==Delta)cnt.irregular_graphs++;
    if(N===d*d+Math.floor(d/2)||N===d*d+Math.floor(d/2)+1)cnt.nearest_band_controls++;
    spectrum.sort((a,b)=>b-a);spectrum.shift();
    const X=spectrum.filter(x=>abs(x)>2).map(x=>x*L);
    for(const h of [4*L,5*L+L/4,7*L+L/2])multiset(X,h,"graph");
  }
  graph([["triangle",1],["triangle",1]]);
  graph([["windmill",3]]);
  for(let j=0;j<120;j++){
    const p=[];for(let k=0;k<1+rnd(4);k++)p.push([rnd(2)?"star":"windmill",3+rnd(6)]);
    graph(p);
  }
  return cnt;
}
console.log(JSON.stringify(runAudit(),null,2));
