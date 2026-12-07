function replayExtremePins() {
  let seed = 1324365;
  function rnd(modulus) {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed % modulus;
  }
  function check(test, message) {
    if (!test) throw Error(message);
  }
  function add(map, key, count=1) { map.set(key, (map.get(key)||0)+count); }
  function choose2(n) { return n*(n-1)/2; }
  const result = {configurations:0, rows:0, pin_choices:0, total_selected_labels:0, foreign_edges:0,
    horizontal_pairs:0, unsafe_far_pairs:0, safe_frequent_labels:0, horizontal_frequent_labels:0,
    unsafe_frequent_labels:0, maximum_extra_sites:0, localized_spoke_equalities:0};
  for(let trial=0;trial<420;trial++) {
    const m=2+rnd(5), rows=[], usedY=new Set(), core=[];
    for(let i=0;i<m;i++) {
      let y=trial%3? i : i*i;
      if(trial%5===0) y+=i*4;
      const w=3+rnd(10), X=new Set();
      while(X.size<w) {
        let x=trial%4===0?X.size:rnd(3*w+1);
        if(trial%7===0) x=2*x-i;
        X.add(x);
      }
      const xs=[...X].sort((a,b)=>a-b);
      rows.push({y,xs,w});usedY.add(y);core.push(...xs.map(x=>[x,y]));
    }
    const heightWeights=new Map(rows.map(r=>[r.y,r.w]));
    const n0=core.length, extra=trial%6;
    const A=core.concat(Array.from({length:extra},(_,i)=>[i*3,50+i]));
    const n=A.length, edges=[], spectrum=new Map();
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
      const dx=A[a][0]-A[b][0],dy=Math.abs(A[a][1]-A[b][1]),s=dx*dx+dy*dy;
      edges.push({s,v:dy,out:b>=n0});add(spectrum,s);
    }
    const caps=new Map();
    for(let i=0;i<m;i++)for(let j=i;j<m;j++){
      const v=rows[j].y-rows[i].y,q=Math.min(rows[i].w,rows[j].w);
      if((caps.get(v)?.q||0)<q)caps.set(v,{v,q,i,j});
    }
    const selected=[...caps.values()].sort((a,b)=>b.q-a.q||a.v-b.v).slice(0,m);
    const widths=rows.map(r=>r.w).sort((a,b)=>b-a);
    const classes=selected.map((s,i)=>{
      const q=widths[i];check(s.q>=q,"selection dominance");
      const raw=[rows[s.i].xs.slice(0,q),rows[s.j].xs.slice(0,q)];
      const tags=raw.flatMap((xs,side)=>xs.map(x=>({x,side}))).sort((a,b)=>a.x-b.x||a.side-b.side);
      const cut=Math.floor(q/2), first=tags.slice(0,cut), remaining=tags.slice(cut);
      const side=first.filter(z=>z.side===0).length*2>=cut?0:1;
      const pins=first.filter(z=>z.side===side).map(z=>z.x),xs=remaining.filter(z=>z.side!==side).map(z=>z.x);
      check(pins.length*2>=cut&&xs.length>=q-cut,"extreme pins");
      return pins.map(a=>{
        const palette=new Set(xs.map(x=>(x-a)**2+s.v**2));
        check(xs.every(x=>x>=a)&&palette.size===xs.length,"spectrum injectivity");
        let J=0;for(const edge of edges)if(!edge.out&&edge.v!==s.v&&palette.has(edge.s))J++;
        return {v:s.v,palette,J};
      });
    });
    const d=Math.ceil(5*n0/8),horiz=rows.reduce((s,r)=>s+choose2(r.w),0);
    const safe=new Map([...caps.keys()].filter(v=>v>0).map(v=>[v,8*rows.reduce((s,r)=>s+Math.min(r.w,heightWeights.get(r.y+v)||0),0)<=3*n0]));
    let unsafeFar=0;
    if(rows.every(r=>r.w<d)) {
      for(let i=0;i<n0;i++)for(let j=i+d+1;j<n0;j++) {
        const gap=core[j][1]-core[i][1];check(gap>0,"far rank horizontal");
        if(!safe.get(gap)){
          check(core[i][1]===core[j-d][1]&&core[i+d][1]===core[j][1],"two rank shifts");
          unsafeFar++;
        }
      }
      check(2*unsafeFar<=horiz,"disjoint far injections");
    } else check([...safe.values()].every(Boolean),"large level makes all gaps safe");
    const unsafe=edges.filter(e=>!e.out&&e.v>0&&!safe.get(e.v)).length;
    const out=choose2(n)-choose2(n0);
    const pins=classes.map(C=>C[rnd(C.length)]);
    const assigned=new Map();
    for(const pin of pins)for(const s of pin.palette)if(s>0&&!assigned.has(s))assigned.set(s,pin.v);
    const J=pins.reduce((s,x)=>s+x.J,0)+out;
    let P=0,S=0,U=0;
    for(const [s,v] of assigned) if(spectrum.get(s)>n){
      if(v===0)P++;else if(safe.get(v)) S++;else U++;
    }
    check(P*P<=2*J&&n0*S<=4*J&&(n+1)*U<=unsafe+J,"assigned frequent budgets");
    let ownedForeign=0;
    for(const e of edges)if(assigned.has(e.s)&&(e.out||assigned.get(e.s)!==e.v))ownedForeign++;
    check(ownedForeign<=J,"foreign-edge ownership");
    const t=4+rnd(9),base=rows[0],groups=new Map();
    for(const p of A)add(groups,Math.abs(p[1]-base.y));
    const thin=A.filter(p=>groups.get(Math.abs(p[1]-base.y))<=t),totals=new Map(),byHeight=new Map();
    for(const p of thin)for(const x of base.xs){
      const y=Math.abs(p[1]-base.y),s=(x-p[0])**2+y*y;add(totals,s);add(byHeight,`${s}:${y}`);
    }
    const Q=[...totals.values()].reduce((s,c)=>s+c*c,0),Qequal=[...byHeight.values()].reduce((s,c)=>s+c*c,0);
    check((base.w*thin.length)**2<=(spectrum.size+1)*Q&&Qequal<=2*base.w*t*thin.length,"thin energy");
    result.configurations++;result.rows+=m;result.pin_choices+=classes.reduce((s,c)=>s+c.length,0);
    result.total_selected_labels+=assigned.size;result.foreign_edges+=ownedForeign;result.horizontal_pairs+=horiz;
    result.unsafe_far_pairs+=unsafeFar;result.safe_frequent_labels+=S;result.horizontal_frequent_labels+=P;
    result.unsafe_frequent_labels+=U;result.maximum_extra_sites=Math.max(result.maximum_extra_sites,extra);
    result.localized_spoke_equalities+=Q;
  }
  return result;
}
console.log(JSON.stringify(replayExtremePins(),null,2));
