function verify() {
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  let cubes=0,degreeChecks=0,weighted=0,histograms=0,layers=0;
  let seed=423987;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  const pow=(p,k)=>p**k;
  const hist=(q,f,p=0)=>{const h=Array(q).fill(0);for(let x=0;x<q;x++)if(!p||x%p===0)h[f(x)]++;return h};
  const count=(h,q)=>{let n=0;const support=h.map((v,i)=>v?i:-1).filter(i=>i>=0);for(const x of support)for(const y of support)n+=h[x]*h[y]*h[(2*q-x-y)%q];return n};
  for(const [p,maxK] of [[2,10],[3,6],[5,4],[7,3],[11,3],[13,2]]) {
    let Cp=0;
    for(let k=1;k<=maxK;k++){
      const q=pow(p,k), f=x=>(x*x%q)*x%q;
      const h=hist(q,f), hd=hist(q,f,p), T=count(h,q), primitive=T-count(hd,q);
      if(k===1)Cp=primitive;
      const R=Math.ceil(k/3), denom=q*q;
      let numerator=0;
      for(let r=0;r<R;r++){
        const l=k-3*r;
        numerator+=p===3&&l>=2?2*denom:Cp*(denom/(p*p));
      }
      numerator+=p**(3*(k-R));
      assert(T===numerator,`formula ${p} ${k}`);cubes++;
      assert(primitive===(p===3&&k>=2?2*q*q:Cp*(q/p)**2),"primitive");cubes++;
      const roots=Array.from({length:q},()=>[]);
      for(let x=0;x<q;x++)roots[f(x)].push(x);
      const degree=Array(q).fill(0);
      let direct=0;
      const w=Array.from({length:q},()=>rand()%6);
      let wt=0;
      for(let x=0;x<q;x++)for(let y=0;y<q;y++){
        for(const z of roots[(2*q-f(x)-f(y))%q]){
          if(x%p===0&&y%p===0&&z%p===0)continue;
          degree[x]++;direct++;if(q<=343)wt+=w[x]*w[y]*w[z];
        }
      }
      assert(direct===primitive,"direct primitive tally");
      for(const d of degree){assert(d<=6*q,"degree bound");degreeChecks++}
      if(q<=343){
        const defect=w.reduce((s,v)=>s+5-v,0);
        assert(wt>=125*primitive-450*q*defect,"weighted deletion");weighted++;
      }
      const e=p===3?1:0,hExp=2*e+1;
      for(let t=0;t<8;t++){
        const coeff=Array.from({length:4},()=>rand()%q);
        const g=x=>{
          let v=0;for(let i=coeff.length-1;i>=0;i--)v=(v*x+coeff[i])%q;
          return f(x)*((1+(p**hExp)*v)%q)%q;
        };
        const hg=hist(q,g);
        assert(hg.every((v,i)=>v===h[i]),"near-cubic unit factor");histograms++;
        for(let r=1;r<k;r++){
          const a=Array(q).fill(0),b=Array(q).fill(0);
          for(let x=0;x<q;x+=p**r){a[f(x)]++;b[g(x)]++}
          assert(a.every((v,i)=>v===b[i]),"valuation-ball preservation");layers++;
        }
      }
    }
  }
  return {cubes,degreeChecks,weighted,histograms,layers};
}
console.log(JSON.stringify(verify()));
