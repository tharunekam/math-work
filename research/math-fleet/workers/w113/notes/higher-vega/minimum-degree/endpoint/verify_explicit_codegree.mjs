function replay(maxOrder = 7) {
  const require = (v, m) => { if (!v) throw Error(m) };
  const pop = x => { let k = 0; for (; x; x &= x-1) k++; return k };
  const sum = a => a.reduce((s,x) => s+x, 0);
  const byOrder = [];
  for (let n=2; n<=maxOrder; n++) {
    const all = (1<<n)-1;
    const out = {n, labelled_triangle_free:0, maximal:0, weighted_graphs:0, shattered_sets:0,
      weighted_shattered_systems:0, distinct_neighbourhood_pairs:0, low_codegree_triples:0,covered_neighbourhoods:0};
    const examine = rows => {
      out.labelled_triangle_free++;
      for (let i=0;i<n;i++) for (let j=0;j<i;j++) {
        if (!(rows[i]>>j&1) && !(rows[i]&rows[j])) return;
      }
      out.maximal++;
      const distinct = Array.from(new Set(rows));
      const systems = [];
      for (let a=1;a<=all;a++) {
        const traces = new Map();
        for (let i=0;i<n;i++) traces.set(rows[i]&a,i);
        if (traces.size === (1<<pop(a))) systems.push([a, traces]);
      }
      out.shattered_sets += systems.length;
      for (const weights of [rows.map(()=>1), rows.map((_,i)=>1+(i*i+3*i+1)%7)]) {
        out.weighted_graphs++;
        const W = sum(weights), mass = Array(1<<n).fill(0);
        for (let x=1;x<=all;x++) mass[x]=mass[x&(x-1)]+weights[31-Math.clz32(x&-x)];
        let codeg=W, minDeg=W;
        for(let i=0;i<n;i++) {
          minDeg=Math.min(minDeg,mass[rows[i]]);
          for(let j=0;j<=i;j++) if(!(rows[i]>>j&1)) codeg=Math.min(codeg,mass[rows[i]&rows[j]]);
        }
        for(let i=0;i<n;i++)for(let j=0;j<i;j++) {
          if(rows[i]!==rows[j]) {require(mass[rows[i]^rows[j]]>=codeg,'positive trace separation'); out.distinct_neighbourhood_pairs++;}
          if(rows[i]>>j&1)continue;
          const a=mass[rows[i]&rows[j]];
          for(let z=0;z<n;z++) if ((rows[i]>>z&1)&&(rows[j]>>z&1)) {
            require(!(rows[i]&rows[z])&&!(rows[j]&rows[z]),'three neighbourhoods');
            const core=[rows[i],rows[j]&~rows[i],rows[z]];
            const reassignTimes3=sum(core.map(x=>Math.max(0,W-3*mass[x])));
            const degreeLoss=Math.max(0,W-3*minDeg);
            require(reassignTimes3<=3*degreeLoss+3*a,'equitable reassignment');
            const omitted=W-mass[core[0]|core[1]|core[2]];
            require(omitted<=degreeLoss+a,'three independent sets cover all but the codegree and degree deficits');
            out.covered_neighbourhoods++;
            out.low_codegree_triples++;
          }
        }
        for(const [a,traces] of systems){
          const d=pop(a), half=1<<(d-1); let total=0;
          for(const [s,x] of traces)for(let i=0;i<n;i++)if((a>>i&1)&&!(s>>i&1))total+=mass[rows[i]&rows[x]];
          require(total>=codeg*d*half&&total<=W*half,'weighted shattering sum');
          for(let z=0;z<n;z++){
            const k=pop(rows[z]&a);
            const adjacent = Array.from(traces.values()).filter(x=>rows[z]>>x&1).length;
            require(k*adjacent<=k*(1<<(d-k))&&k*adjacent<=half,'vertex shattering contribution');
          }
          require(codeg*d<=W,'VC dimension');
          out.weighted_shattered_systems++;
        }
        for(let a=0;a<=all;a++){
          const k=pop(a), t=new Set(distinct.map(x=>x&a)).size;
          const d=Math.max(0,...systems.map(([s])=>pop(s)));
          let bin=1,total=1;for(let j=1;j<=Math.min(d,k);j++){bin=bin*(k-j+1)/j;total+=bin;}
          require(t<=total,'Sauer traces');
        }
      }
    };
    const visit=(rows,i)=>{
      if(i===n){examine(rows);return;}
      for(let b=0;b<(1<<i);b++){
        let independent=true;
        for(let v=0;v<i;v++)if((b>>v&1)&&(rows[v]&b)){independent=false;break;}
        if(!independent)continue;
        let r=rows.map((x,v)=>x|((b>>v&1)<<i)); r.push(b);visit(r,i+1);
      }
    };
    visit([],0);byOrder.push(out);
  }
  for(let h=1n;h<=431n;h++) require((1n<<(14n*h))>24n*h,'packing start');
  const cDen=2n**430n, small=10n**270n;
  require((2n*cDen-1n).toString(2).length===431,'ceiling log2');
  require(10n**130n<4n*cDen&&cDen<3n*10n**129n,'binary to decimal brackets');
  require(2n**100n<10n**31n,'decimal log2');
  require(24n*431n*3n*10n**129n*31n<100n*10n**133n,'decimal shortcut');
  require(64n*(4n*cDen+small)*10n**129n<27n*cDen*small,'tripartite cube root');
  require((3n*cDen+small)*10n**128n<cDen*small,'uncovered');
  require(450n*10n**83n+1n<451n*10n**83n,'pointwise cyclic deletion');
  require(451n*10n**225n+1n<452n*10n**225n,'total cyclic deletion');
  require(904n*10n**225n+1n<1000n*10n**225n,'cyclic mean shortfall');
  return {format:1, independent_data:'all labelled simple triangle-free graphs by independent-neighborhood vertex extension',by_order:byOrder,
    packing_comparison:'2^(14h)>24h for every 1<=h<=431; also follows for every h>=1 by induction',
    c:'2^-430',u:'2^430',h:431,M:'2^(16*u*h)',D_M:'ceil((M+1)^((M+1)/2))',g:'min(10^-270,1/(12000000*D_M))',kappa:'g^2/16',single_decimal_floor:'10^(-10^(10^133))'};
}

console.log(JSON.stringify(replay(), null, 2));
