// Exact scaled Eisenstein-coordinate regression; run with node vacancy-line-check.js.
function vacancyLineCheck() {
  const q=1000, norm=(x,y)=>x*x+x*y+y*y, key=(i,j)=>`${i},${j}`;
  let seed=57202612;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const stats={q,seed:57202612,attempted:0,feasible:0,clean_line_tests:0,good_label_tests:0,near_pair_tests:0,two_vacancy_examples:0,zero_vacancy_examples:0,one_vacancy_examples:0,max_gain:0,discrepancies:0};
  function check(a) {
    stats.attempted++;
    for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
      let [x,y,u,v]=a[i],[X,Y,U,V]=a[j];
      if(norm(q*(x-X)+u-U,q*(y-Y)+v-V)<q*q)return;
    }
    stats.feasible++;
    const J=new Set(a.map(([i,j])=>key(i,j))), N=new Map();
    let B=0;
    for(const [i,j,u,v] of a) {
      B=Math.max(B,norm(u,v));
      for(let dx=-2;dx<=2;dx++)for(let dy=-2;dy<=2;dy++)
        if(norm(q*dx-u,q*dy-v)<q*q)N.set(key(i+dx,j+dy),[i+dx,j+dy]);
    }
    const V=[...N].filter(([k])=>!J.has(k)).map(([,ij])=>ij), g=V.length;
    if(!g)stats.zero_vacancy_examples++;
    if(g===1)stats.one_vacancy_examples++;
    stats.max_gain=Math.max(stats.max_gain,g);
    const lk=[(i,j)=>j,(i,j)=>i,(i,j)=>i+j], proj=[(u,v)=>2*u+v,(u,v)=>u+2*v,(u,v)=>v-u];
    const rows=lk.map(f=>new Set(V.map(([i,j])=>f(i,j))));
    const sums=lk.map(()=>new Map()), counts=lk.map(()=>new Map());
    for(const [i,j,u,v] of a)for(let d=0;d<3;d++){
      const k=lk[d](i,j);
      sums[d].set(k,(sums[d].get(k)||0)+norm(u,v));
      if(u||v)counts[d].set(k,(counts[d].get(k)||0)+1);
    }
    const L=Math.max(1,...counts.flatMap(m=>[...m.values()]));
    const assert=x=>{if(!x){stats.discrepancies++;throw Error(JSON.stringify({a,V,B,L,stats}));}};
    assert(N.size===a.length+g);
    let bad=0;const good=[];
    for(const [i,j,u,v] of a){
      let clean=0;
      for(let d=0;d<3;d++)if(!rows[d].has(lk[d](i,j))){
        clean++;stats.clean_line_tests++;
        assert(Math.abs(proj[d](u,v))*q<=4*sums[d].get(lk[d](i,j)));
      }
      if(clean>=2){stats.good_label_tests++;assert(norm(u,v)*q*q<=16*L*L*B*B);good.push(true);}
      else {bad++;good.push(false);}
    }
    assert(bad<=3*g*(g-1));
    assert(bad<=rows[0].size*rows[1].size+rows[0].size*rows[2].size+rows[1].size*rows[2].size-3*g);
    if(B>0&&16*L*L*B<q*q)assert(g>=2);
    for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)if(good[i]&&good[j]){
      let [x,y,u,v]=a[i],[X,Y,U,W]=a[j];
      const n=norm(q*(x-X)+u-U,q*(y-Y)+v-W);
      if(n<=1050*1050&&B<=10000){
        stats.near_pair_tests++;
        assert(norm(x-X,y-Y)===1);
        // n/q^2 <= (1+8 L B/q^2)^2, exact.
        assert(BigInt(n)*BigInt(q*q)<=BigInt(q*q+8*L*B)**2n);
      }
    }
    return g;
  }
  // All tiny displacements of one site, including the sharp two-vacancy ray.
  for(let u=-20;u<=20;u++)for(let v=-20;v<=20;v++)check([[0,0,u,v]]);
  for(let t=1;t<=99;t++){if(check([[0,0,t,t]])!==2)throw Error("sharp example");stats.two_vacancy_examples++;}
  // Coherent translations and dilations of dense rhombus patches.
  for(let L=2;L<=12;L++)for(let t=0;t<=5;t++)for(let d=0;d<4;d++){
    let a=[];for(let i=0;i<L;i++)for(let j=0;j<L;j++)a.push([i,j,t*i+d,t*j-d]);
    check(a);
  }
  // Arbitrary sparse and dense finite perturbations. Reject nonpackings before testing.
  for(let trial=0;trial<6000;trial++){
    let a=[];const rate=1+rnd(8);
    for(let i=-3;i<=3;i++)for(let j=-3;j<=3;j++)if(rnd(10)<rate)
      a.push([i,j,rnd(11)-5,rnd(11)-5]);
    if(a.length)check(a);
  }
  return stats;
}
console.log(JSON.stringify(vacancyLineCheck(),null,2));
