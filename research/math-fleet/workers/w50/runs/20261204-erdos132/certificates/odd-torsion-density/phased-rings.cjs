function audit(orders,rounds) {
  const poly = new Map();
  function divide(a,b) {
    let r=a.slice(), out=Array(a.length-b.length+1).fill(0n);
    for(let j=out.length-1;j>=0;j--) {
      const v=r[j+b.length-1]; out[j]=v;
      for(let i=0;i<b.length;i++) r[i+j]-=v*b[i];
    }
    if(r.some(x=>x!==0n))throw Error('nonexact monic division');
    return out;
  }
  function cyclotomic(n) {
    if(poly.has(n))return poly.get(n);
    let a=Array(n+1).fill(0n);a[0]=-1n;a[n]=1n;
    for(let d=1;d<n;d++)if(n%d===0)a=divide(a,cyclotomic(d));
    poly.set(n,a);return a;
  }

  let seed=6171619;
  function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
  function sample(q,k){const v=Array.from({length:q},(_,i)=>i);for(let i=0;i<k;i++){const j=i+next(q-i);[v[i],v[j]]=[v[j],v[i]];}return v.slice(0,k);}
  function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
  const totals={sets:0,pairs:0,rows:0,row_pairs:0,paired_observations:0,coset_pairs:0,
    regular_chord_classes:0,rare_old_values:0,odd_cases:0,even_cases:0,sharp_regular_sets:0};
  const reports=[];
  for(const q of orders) {
    const M=q*4/gcd(q,4),step=M/q,quarter=M/4,L=cyclotomic(M),d=L.length-1;
    const pow=[],mod=(n,m)=>(n%m+m)%m;
    let x=Array(d).fill(0n);x[0]=1n;
    for(let i=0;i<M;i++){pow.push(x);const t=x[d-1];x=[0n,...x.slice(0,-1)];for(let j=0;j<d;j++)x[j]-=t*L[j];}
    if(x.some((v,j)=>v!==(j?0n:1n)))throw Error('bad cyclotomic order');
    const tr=pow.map((p,i)=>p.map((v,j)=>v+pow[mod(-i,M)][j]));
    const amps=[[5,0],[3,4],[3,-4],[0,5],[-5,0],[1,2],[1,-2],[3,5],[-1,3],[5,1],[2,0],[-2,0],[4,3],[4,-3],[0,0]];
    const origin=amps.length-1,cache=new Map(),pointKey=[],rot=[],dio=[];
    function point(a,b,i){return pow[mod(step*i,M)].map((v,j)=>BigInt(a)*v+BigInt(b)*pow[mod(step*i+quarter,M)][j]).join(',');}
    for(let t=0;t<amps.length;t++){
      const [a,b]=amps[t],one=Array.from({length:q},(_,i)=>point(a,b,i)),other=Array.from({length:q},(_,i)=>point(a,-b,i));
      pointKey[t]=one;rot[t]=one.slice().sort()[0];dio[t]=[...one,...other].sort()[0];
    }
    function label(u,v,delta){
      const k=mod(delta,q),sig=[u,v,k].join('/');if(cache.has(sig))return cache.get(sig);
      const [a,b]=amps[u],[c,e]=amps[v],ip=BigInt(a*c+b*e),iq=BigInt(b*c-a*e);
      const ans=tr[k*step].map((t,j)=>-ip*t-iq*tr[mod(k*step+quarter,M)][j]);
      ans[0]+=BigInt(a*a+b*b+c*c+e*e);const key=ans.join(',');cache.set(sig,key);return key;
    }
    const all=Array.from({length:q},(_,i)=>i);const allOld=new Set(all.slice(1).map(i=>label(0,0,i)));
    const zero=label(origin,origin,0);
    let maxCross=0,maxOrd=0;
    for(let r=0;r<rounds;r++){
      const j=r%7===0?q:5+next(q-4),B=sample(q,j);const store=new Map();
      function add(t,i){store.set(pointKey[t][i],[t,i]);}
      for(const i of B)add(0,i);
      if(r%7!==0){
        for(const t of sample(origin,1+next(7))){
          const k=1+next(q);for(const i of sample(q,k))add(t,i);
        }
        if(r%2)add(origin,0);
      }
      const S=[...store.values()],n=S.length,counts=new Map(),O=new Set();
      for(let u=0;u<j;u++)for(let v=0;v<u;v++)O.add(label(0,0,B[u]-B[v]));
      if(2*O.size<j-1||j*2>q&&O.size!==Math.floor(q/2))throw Error('old chord span');
      for(let u=0;u<n;u++)for(let v=0;v<u;v++){
        const [t,i]=S[u],[s,k]=S[v];const l=label(t,s,i-k);if(l===zero)throw Error('point duplicate');
        counts.set(l,(counts.get(l)||0)+1);
      }
      const groups=new Map(),cosets=new Map();
      for(const s of S){if(s[0]===origin)continue;groups.set(dio[s[0]],s);cosets.set(rot[s[0]],s);}
      const reps=[...groups.values()],g=reps.length,rows=[];
      for(const [t,i] of reps){
        const h=new Map();
        for(const b of B){const l=label(t,0,i-b);h.set(l,(h.get(l)||0)+1);}
        const diag=[...h.values()].reduce((x,y)=>x+y*y,0);if(diag>2*j)throw Error('diagonal count');
        for(const [other,prev] of rows){
          let joined=0;for(const [val,k] of h)joined+=k*(prev.get(val)||0);
          if(joined>(q%2?8:44))throw Error('cross incidence cap');
          if(amps[t][0]**2+amps[t][1]**2===amps[other][0]**2+amps[other][1]**2&&joined)throw Error('equal shell classes');
          maxCross=Math.max(maxCross,joined);totals.paired_observations+=joined;totals.row_pairs++;
        }
        rows.push([t,h]);
      }
      const allCos=[...cosets.values()];
      for(let i=0;i<allCos.length;i++)for(let k=0;k<=i;k++){
        const [u]=allCos[i],[v]=allCos[k];
        if(amps[u][0]**2+amps[u][1]**2===25&&amps[v][0]**2+amps[v][1]**2===25)continue;
        const hit=all.map(t=>label(u,v,t)).filter(z=>allOld.has(z)),values=new Set(hit);
        if(q%2&&hit.length>4||values.size>(q%2?4:22))throw Error('two-coset angular bank');
        maxOrd=Math.max(maxOrd,values.size);totals.coset_pairs++;
      }
      const R=[...counts.values()].filter(v=>v<=n).length,D=counts.size,ell=O.size;
      const bad=[...O].filter(v=>counts.get(v)>n).length;
      const cap=q%2?(g-1)*(4*g+2):1+22*(g-1)*(g+1);
      if(bad>cap||ell>R+cap)throw Error('dihedral chord count');
      if(j*j*g>(D+1)*(2*j+(q%2?8:44)*(g-1)))throw Error('aggregated coincidence count');
      const K=q%2?16:100;if((j-1)*j*j>2*R*j*j+2*K*n*n)throw Error('half survival');
      if(r%7===0&&R!==Math.floor(q/2))throw Error('regular sharp family');
      totals.sets++;totals.pairs+=n*(n-1)/2;totals.rows+=g;totals.regular_chord_classes+=ell;totals.rare_old_values+=ell-bad;
      if(q%2)totals.odd_cases++;else totals.even_cases++;if(r%7===0)totals.sharp_regular_sets++;
    }
    reports.push({q,field_order:M,degree:d,maximum_cross_coincidences:maxCross,maximum_nonunit_bank_values:maxOrd});
  }
  return {source:'exact cyclotomic power basis of Q(zeta_lcm(q,4)), Gaussian integer observers',orders,rounds,totals,reports};
}

const orders=[9,12,15,16,17,18,19,21,24,25,27,30,31,36,41,48,51,60,67,75];
process.stdout.write(JSON.stringify(audit(orders,48),null,2)+'\n');
