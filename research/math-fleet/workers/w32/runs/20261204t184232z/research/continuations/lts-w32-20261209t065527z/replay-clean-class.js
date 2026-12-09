function replay(before,after){
 const primes=before.primes.map(BigInt),pi=before.factors.map(z=>z.map(BigInt)),q=BigInt(before.q);
 const mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const root=pi.map(([u,v],i)=>{let p=primes[i];for(let r=0n;r<p;r++)if(mod(u+r*v,p)===0n)return r;throw Error("root")});
 const norm=([x,y])=>x*x+y*y,dist=(a,b)=>norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const cap=(c,D,L)=>{const v=BigInt(c)*L-L-D;return v<=0n||v*v<=4n*L*D};
 const prep=records=>records.map(t=>{
   let z=t.z.map(BigInt),Z=1n,slots=[],res=[];
   for(let i=0;i<primes.length;i++){let p=primes[i],r=root[i],a=mod(z[0]+r*z[1],p)===0n,b=mod(z[0]-r*z[1],p)===0n;assert(a||b,"norm cone");let slot=a&&b?2:a?0:1;slots.push(slot);if(slot===2)Z*=p;res.push([0,1].map(w=>{if(slot!==2&&slot!==w)return null;let u=pi[i][0],v=w===0?pi[i][1]:-pi[i][1];let x=z[0]*u+z[1]*v,y=z[1]*u-z[0]*v;assert(x%p===0n&&y%p===0n,"gaussian quotient");return mod(x/p+(w===0?r:-r)*y/p,p)}))}
   assert(Z===BigInt(t.Z)&&slots.join()===t.slots.join(),"exact type");
   return {z,Z,slots,res,idx:t.idx};
 });
 let totals={pairs:0,valuationChecks:0,cleanClassChecks:0,histogramChecks:0,capacityChecks:0,simultaneousEvents:0},results=[];
 for(let m=0;m<after.results.length;m++)for(let phase of ["before","after"]){
   let r=after.results[m],source=phase==="before"?before.results[m].optimized.map(g=>g.flatMap(t=>t.pts.map(z=>({...t,z})))):r.coordinates;
   let [A,B]=source.map(prep),n=r.n,seen=new Set(),R=0n;
   for(const t of [...A,...B]){let k=t.z.join();assert(!seen.has(k),"disjoint");seen.add(k);assert(norm(t.z)%q===0n,"norm");if(norm(t.z)>R)R=norm(t.z)}
   let groups=[A,B].map(s=>{let g=new Map();for(let x of s){if(!g.has(x.idx))g.set(x.idx,[]);g.get(x.idx).push(x)}return [...g.values()].map(pts=>{let D=0n;for(let x of pts)for(let y of pts)if(dist(x.z,y.z)>D)D=dist(x.z,y.z);return{pts,D,head:pts[0]}})});
   const rows=[A,B].map(s=>s.map(()=>new Map())),palette=new Set();let G=0n,dirty=[0,0],dirtyEdges=0,shared=0;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
     let a=A[i],b=B[j],k=dist(a.z,b.z);assert(k>0n,"positive");let e=q/gcd(q,k),h=k*e/q,d=gcd(a.Z,b.Z);
     assert(k*e%q===0n&&h%d===0n,"normalization");
     palette.add(k);G=gcd(G,k);let ds=[gcd(h,a.Z)!==d,gcd(h,b.Z)!==d],verified=[false,false];let slots=[a,b];
     for(let t=0;t<2;t++){let s=slots[t],o=slots[1-t];for(let p=0;p<primes.length;p++)if(s.slots[p]===2&&o.slots[p]!==2){let P=primes[p],w=o.slots[p],eq=s.res[p][w]===o.res[p][w];assert(eq===(h%P===0n)&&eq===(k%(P*P)===0n),"extra valuation");totals.valuationChecks++;verified[t]||=eq}}
     assert(ds[0]===verified[0]&&ds[1]===verified[1],"dirty union");
     for(let t=0;t<2;t++){let row=rows[t][t===0?i:j];let krow=row.get(k);if(!krow){krow={classes:new Set(),clean:new Set(),count:0,dirty:0};row.set(k,krow)}krow.classes.add(d);krow.count++;if(ds[t]){dirty[t]++;krow.dirty++}else krow.clean.add(d)}
     if(ds.some(Boolean))dirtyEdges++;
     assert([primes.slice(0,5),primes.slice(5)].every(block=>block.some(p=>d%p===0n&&k%(p*p)===0n)),"shared both");shared++;totals.pairs++;
   }
   let cross=0,within=0,cleanWithin=0,cleanRows=0,min=[n,n],actualDirtyBound=0;
   for(let t=0;t<2;t++)for(const row of rows[t]){let qrow=0,crow=0,irow=0,cleanCount=0,cleanLabels=0;for(const v of row.values()){
      assert(v.clean.size<=1,"clean class uniqueness");
      assert(v.classes.size-1<=v.dirty,"actual cross deficit");
      qrow+=v.dirty;crow+=v.classes.size-1;irow+=v.count-v.classes.size;
      cleanCount+=v.count-v.dirty;if(v.clean.size)cleanLabels++;
      totals.cleanClassChecks++;
    }
    assert(row.size>=n-qrow-(cleanCount-cleanLabels),"clean pinned inequality");
    cross+=crow;within+=irow;cleanWithin+=cleanCount-cleanLabels;cleanRows+=cleanLabels;actualDirtyBound+=qrow;min[t]=Math.min(min[t],row.size);
   }
   assert(actualDirtyBound===dirty[0]+dirty[1],"dirty rows");
   // Separate histogram reconstruction by exact type pair, for all nonempty subsets of one-sided full primes.
   let single=[0,0],union=[0,0],weighted=[0,0];
   for(const ga of groups[0])for(const gb of groups[1])for(let side=0;side<2;side++){
      let gs=side===0?ga:gb,gt=side===0?gb:ga;
      let ps=[];for(let p=0;p<primes.length;p++)if(gs.head.slots[p]===2&&gt.head.slots[p]!==2)ps.push([p,gt.head.slots[p]]);
      for(let bits=1;bits<(1<<ps.length);bits++){
        let selected=ps.filter((_,i)=>bits>>i&1),F=selected.reduce((a,[p])=>a*primes[p],1n);
        let hist=g=>{let H=new Map();for(let x of g.pts){let k=selected.map(([p,w])=>x.res[p][w]).join(",");H.set(k,(H.get(k)||0)+1)}for(let c of H.values()){assert(cap(c,g.D,q*g.head.Z*F),"affine cell capacity");totals.capacityChecks++}return H};
        let H=hist(gs),I=hist(gt),dot=0,actual=0;
        for(let [k,c] of H)dot+=c*(I.get(k)||0);
        for(let a of gs.pts)for(let b of gt.pts){let k=dist(a.z,b.z);if(selected.every(([p])=>k%(primes[p]*primes[p])===0n))actual++}
        assert(dot===actual,"histogram actual count");totals.histogramChecks++;
        const sign=selected.length%2===1?1:-1;union[side]+=sign*actual;if(selected.length===1)single[side]+=actual;else totals.simultaneousEvents+=actual;
        weighted[side]+=actual;
      }
   }
   assert(union[0]===dirty[0]&&union[1]===dirty[1],"inclusion exclusion");
   const expected=phase==="before"?r.initial:r.final;
   assert(palette.size===expected.K&&cross===expected.cross&&G===1n&&min[0]===expected.minA&&min[1]===expected.minB,"replay stats");
   assert(R<=BigInt(expected.radialNormCap),"radius");
   results.push({n,phase,K:palette.size,cross,within,cleanWithin,cleanRows,minA:min[0],minB:min[1],dirtyA:dirty[0],dirtyB:dirty[1],dirtyEdges,onePrimeIncidences:single,unionByInclusionExclusion:union,shared,gcd:String(G),maxNorm:String(R)});
 }
 return {kind:"research-only independent same-worker expanded-dot-product and finite-field valuation replay",totals,results};
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))),null,2));
