// All labels are exact elements of Q[z]/Phi_q(z), represented by integral
// power-basis coefficients. Signed scalar coordinates encode both aligned grids.
function replay(orders, perProfile) {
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
  const scalar=5;
  let seed=0x4c632c11;
  function rnd(n) {seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
  function sample(q,k) {
    const v=Array.from({length:q},(_,i)=>i);
    for(let j=0;j<k;j++){let b=j+rnd(q-j);[v[j],v[b]]=[v[b],v[j]];}
    return v.slice(0,k);
  }
  let totals={models:0,unordered_pairs:0,conditional_models:0,interval_models:0,
    capped_noncentral_models:0,axis_rows:0,nonaxis_rows:0,old_spoke_sites:0,
    missing_label_checks:0,verified_new_labels:0,ordinary_circle_profiles:0,constructed_old_hit_rows:0,sharp_quartic_rows:0};
  const rows=[];
  for(const q of orders){
    if(q%2===0||q<15)throw Error('requires odd q >=15');
    const m=(q-1)/2,L=cyclotomic(q),d=L.length-1,powers=[];
    let x=Array(d).fill(0n);x[0]=1n;
    for(let i=0;i<q;i++){
      powers.push(x); const last=x[d-1];x=[0n,...x.slice(0,d-1)];
      for(let j=0;j<d;j++)x[j]-=last*L[j];
    }
    if(x.some((v,i)=>v!==(i?0n:1n)))throw Error('bad root order');
    const tr=powers.map((a,i)=>a.map((v,j)=>v+powers[(q-i)%q][j]));
    const memo=new Map();
    function dist(a,b,off){
      off=(off%q+q)%q;off=Math.min(off,q-off);
      const k=[Math.min(a,b),Math.max(a,b),off].join('/');
      if(!memo.has(k)) {
        const u=BigInt(a),v=BigInt(b),w=tr[off].map(c=>-u*v*c);w[0]+=u*u+v*v;
        memo.set(k,w.join(','));
      }
      return memo.get(k);
    }
    const old=new Set(Array.from({length:m},(_,j)=>dist(scalar,scalar,j+1)));
    if(old.size!==m)throw Error('positive chord spectrum');
    const axials=[-7,-5,-3,-2,1,2,3,4,6,7,8];
    const base=Array.from({length:q},(_,i)=>i);
    const hmax=Math.min(8,m-7);
    let profiles=0,minMargin=null;
    for(let h=0;h<=hmax;h++){
      const c=Math.ceil(h/2);
      if(m<7+2*c)continue;
      const maxD=3*m-5-2*c,maxN=3*q-11-4*c;
      for(let rep=0;rep<perProfile;rep++){
        const holes=new Set(sample(q,h)),B=base.filter(i=>!holes.has(i));
        const internal=new Map();
        for(let u=0;u<B.length;u++)for(let v=u+1;v<B.length;v++){
          const l=dist(scalar,scalar,B[u]-B[v]);internal.set(l,(internal.get(l)||0)+1);
        }
        if([...old].some(l=>(internal.get(l)||0)<q-2*h))throw Error('protected chord loss');
        const scalars=rep%6===0?[]:rep%6===1?[-5]:sample(axials.length,1+rep%3).map(i=>axials[i]);
        const sites=B.map(i=>[scalar,i]); if(rep%2)sites.push([0,0]);
        for(const b of scalars){
          const occupied=sample(q,rep%6===1?q:1+rnd(q));
          for(const i of occupied)sites.push([b,i]);
          const anchor=occupied[0],full=new Set(base.map(i=>dist(b,scalar,i-anchor)));
          const kept=new Set(B.map(i=>dist(b,scalar,i-anchor)));const lost=full.size-kept.size;
          if(full.size!==m+1||lost>c)throw Error('row puncture bound');
          const shared=[...full].filter(l=>old.has(l)).length;
          if(shared>2)throw Error('axial affine row');
          totals.axis_rows++;totals.missing_label_checks+=full.size;totals.verified_new_labels+=kept.size-[...kept].filter(l=>old.has(l)).length;
        }
        const counts=new Map();
        for(let u=0;u<sites.length;u++)for(let v=u+1;v<sites.length;v++){
          const [[a,i],[b,j]]=[sites[u],sites[v]], l=dist(a,b,i-j);
          counts.set(l,(counts.get(l)||0)+1);
        }
        const n=sites.length,R=[...counts.values()].filter(v=>v<=n).length,D=counts.size;
        if(D<=maxD){
          totals.conditional_models++;
          if(scalars.length>1||n>2*q+1)throw Error('unique signed orbit');
          if(scalars.length){
            totals.capped_noncentral_models++;
            if(R<m-5-c)throw Error('pure-label lower bound');
          }
        }
        if(n<=maxN){if(R<2)throw Error('canonical frequency check');totals.interval_models++;minMargin=Math.min(minMargin??R-2,R-2);}
        totals.models++;totals.unordered_pairs+=n*(n-1)/2;profiles++;
      }
    }
    // Nonaxial algebraic observers a+b*zeta^t at arbitrary phase.
    const constKey=v=>[String(v),...Array(d-1).fill('0')].join(',');
    for(let t=1;t<=m;t++)for(const [a0,b0] of [[1,2],[1,4],[2,3],[2,7],[3,5],[-1,4],[-3,7]]){
      const a=BigInt(a0),b=BigInt(b0),s=BigInt(scalar);
      const norm=tr[t].map(v=>a*b*v);norm[0]+=a*a+b*b;
      if(norm.join(',')===constKey(0)||norm.join(',')===constKey(s*s))continue;
      const bank=base.map(i=>{
        const v=norm.map((v,j)=>v-s*a*tr[i][j]-s*b*tr[(q+t-i)%q][j]);v[0]+=s*s;return v.join(',');
      });
      const actual=bank.filter(k=>old.has(k)).length;
      if(actual>4)throw Error('old spokes quartic');
      totals.old_spoke_sites+=actual;totals.nonaxis_rows+=Number(new Set(bank).size===q);
    }
    function observer(coeffs) {
      const norm=Array(d).fill(0n);const S=BigInt(scalar);
      for(let j=0;j<coeffs.length;j++){
        const [a,u]=coeffs[j];norm[0]+=a*a;
        for(let k=0;k<j;k++){
          const [b,v]=coeffs[k],T=tr[(u-v+3*q)%q];
          for(let l=0;l<d;l++)norm[l]+=a*b*T[l];
        }
      }
      if(norm.join(',')===constKey(0)||norm.join(',')===constKey(S*S))return null;
      const row=base.map(i=>{const v=norm.slice();v[0]+=S*S;
        for(const [a,u] of coeffs){const T=tr[(u-i+3*q)%q];for(let j=0;j<d;j++)v[j]-=S*a*T[j];}
        return v.join(',');});
      const hits=row.filter(y=>old.has(y)).length;
      if(hits>4)throw Error('constructed old spoke cutoff');
      totals.old_spoke_sites+=hits;return {hits,distinct:new Set(row).size};
    }
    for(let j=1;j<=m;j++){
      const r=observer([[5n,0],[5n,j],[-5n,(j*2+1)%q]]);
      if(r){if(r.hits<1)throw Error('built old hit');totals.constructed_old_hit_rows++;}
    }
    if(q%3===0){
      const k=1-q/3, r=observer([[5n,1],[5n,-1],[5n,k],[5n,-k]]);
      if(!r||r.hits!==4||r.distinct!==m+1)throw Error('sharp four-hit family');
      totals.sharp_quartic_rows++;
    }
    totals.ordinary_circle_profiles++;
    rows.push({q,model_count:profiles,minimum_interval_margin:minMargin});
  }
  return {arithmetic:'integer power basis modulo the exact cyclotomic polynomial',orders,per_profile:perProfile,totals,rows};
}

const orders=Array.from({length:20},(_,i)=>15+2*i);
process.stdout.write(JSON.stringify(replay(orders,32),null,2)+'\n');
