function run() {
  const phis={3:[1,1,1],5:[1,1,1,1,1],7:[1,1,1,1,1,1,1],9:[1,0,0,1,0,0,1],11:[1,1,1,1,1,1,1,1,1,1,1],15:[1,-1,0,1,-1,1,0,-1,1]};
  function test(m,phi) {
    const n=phi.length-1;
    const canonical=(a)=>{
      a=a.slice();
      for(let j=a.length-1;j>=n;j--) if(a[j]) for(let k=0;k<n;k++) a[j-n+k]=(a[j-n+k]||0)-a[j]*phi[k];
      return Array.from({length:n},(_,i)=>a[i]||0);
    };
    const scalar=c=>canonical([c]);
    const zero=scalar(0),one=scalar(1),add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
    const mult=(a,b)=>{const c=Array(2*n-1).fill(0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)c[i+j]+=a[i]*b[j];return canonical(c);};
    const scale=(k,a)=>a.map(v=>k*v);
    const pow=j=>canonical([...Array((j%m+m)%m).fill(0),1]);
    const conj=a=>a.reduce((acc,v,j)=>add(acc,scale(v,pow(-j))),zero);
    const norm=a=>mult(a,conj(a));
    const key=a=>a.join(',');
    const dis=(a,b)=>key(norm(sub(a,b)));
    const roots=Array.from({length:m},(_,j)=>pow(j));
    const orbit=p=>{const t=new Map();for(const z of roots)for(const x of [p,conj(p)]){const y=mult(z,x);t.set(key(y),y);}return [...t.values()].sort((a,b)=>key(a).localeCompare(key(b)));};
    const x=add(scalar(2),pow(1)),y=add(scalar(3),pow(2));
    const cand=[one,scale(-1,one),scalar(3),scalar(-3),x,scale(-1,x),y,mult(x,y),mult(x,conj(y)),scale(-1,mult(x,y)),scale(2,x),scale(3,y)];
    const groups=new Map();
    for(const p of cand){const orbitPts=orbit(p);groups.set(key(orbitPts[0]),{p,pts:orbitPts});}
    const all=[...groups.values()];
    const primary=all.find(g=>g.pts.some(p=>key(p)===key(one)));
    const rest=all.filter(g=>g!==primary);
    const binom=x=>x*(x-1)/2;
    let cases=0,distancePairs=0,totalHoles=0,singletonSamples=0,axialTight=0,mixedTight=0,otherTight=0,equalRadiusDisjoint=0;
    function check(S) {
      const seen=new Map(S.map(p=>[key(p),p])),np=seen.size;
      const present=all.filter(g=>g.pts.some(p=>seen.has(key(p))));
      const c=Number(seen.has(key(zero))),a=present.filter(g=>g.pts.length===m).length,b=present.length-a,g=a+b;
      const K=present.reduce((sum,x)=>sum+x.pts.length,0),holes=K-(np-c),counts=new Map();
      const A=[...seen.values()];for(let i=0;i<np;i++)for(let j=0;j<i;j++){const d=dis(A[i],A[j]);counts.set(d,(counts.get(d)||0)+1);}
      const D=counts.size,R=[...counts.values()].filter(k=>k<=np).length;
      const cols=new Map(),row=present.map(k=>{const z=new Map();for(const u of roots){const d=dis(k.p,u);z.set(d,(z.get(d)||0)+1);cols.set(d,(cols.get(d)||0)+1);}return z;});
      let cross=0;for(let i=0;i<g;i++)for(let j=0;j<i;j++){
        let hits=0,common=0;for(const [d,x] of row[i])if(row[j].has(d)){hits+=x*row[j].get(d);common++;}
        const ai=present[i].pts.length===m,aj=present[j].pts.length===m;
        const cap=ai&&aj?2:(ai||aj?4:8);
        if(common>cap||hits>8)throw Error('pair bound');
        if(key(norm(present[i].p))===key(norm(present[j].p))){if(hits)throw Error('orbit quotient');equalRadiusDisjoint++;}else cross++;
        if(common===cap){if(ai&&aj)axialTight++;else if(ai||aj)mixedTight++;else otherTight++;}
      }
      const H=2*binom(a)+4*a*b+8*binom(b),collision=Array.from(cols.values()).reduce((s,t)=>s+t*t,0);
      if(collision>m*g+a*(m-1)+16*cross)throw Error('collision');
      if((D+1)*collision < (m*g)**2)throw Error('cauchy');
      if(holes>2*R+2*H-a+c-(np%2))throw Error('hole bound');
      if(2*(D+1+H)<K+a)throw Error('Bonferroni');
      if(np===m+g-1&&c===0&&g-1<=m){
        const aa=a-1,bb=b,s=g-1,N=(m-1)/2+aa*(m+1)/2+bb*m;
        const loss=2*binom(aa)+4*aa*bb+8*binom(bb)+2*aa+4*bb+binom(s)+Math.floor(4*s/(s+1));
        if(N-loss>R || R>N+binom(s))throw Error('finite observer formula'); singletonSamples++;
      }
      cases++;totalHoles+=holes;distancePairs+=binom(np);
    }
    for(let t=0;t<35;t++){
      const selected=rest.filter((_,j)=>((j*13+t*11)%19)<(t%12));
      check([...roots,...selected.map(v=>v.p)]);
      const withHoles=[...roots];
      if(t%2)withHoles.push(zero);
      selected.forEach((v,j)=>v.pts.forEach((p,i)=>{if(((i+1)*7+j*3+t)%11<t%8+1)withHoles.push(p);}));
      check(withHoles);
    }
    return {m,cases,distancePairs,totalHoles,singletonSamples,axialTight,mixedTight,otherTight,equalRadiusDisjoint};
  }
  const orders=Object.entries(phis).map(([m,p])=>test(Number(m),p));
  const keys=['cases','distancePairs','totalHoles','singletonSamples','equalRadiusDisjoint'];
  return {orders,totals:Object.fromEntries(keys.map(k=>[k,orders.reduce((s,x)=>s+x[k],0)]))};
}
process.stdout.write(JSON.stringify(run(),null,2)+'\n');
