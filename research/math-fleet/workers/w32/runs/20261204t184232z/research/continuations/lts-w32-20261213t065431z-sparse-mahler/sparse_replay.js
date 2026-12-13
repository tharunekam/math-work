function sparseReplay() {
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
  const norm=a=>a[0]*a[0]+a[1]*a[1];
  const gcd=(a,b)=>{while(b!==0n)[a,b]=[b,a%b];return a};
  const groups=[[[2,1]],[[3,2]],[[4,1]],[[2,1],[3,2],[6,1],[10,1]]];
  const cases=[[11,2,300],[11,3,300],[11,4,300],[11,5,300],[11,6,500],[15,3,300],[15,5,300],[19,3,300]];
  const out=[];
  const bump=(m,k)=>{let v=(m.get(k)||0)+1;m.set(k,v);return v};
  for(const [D,s,cap] of cases){
    const colors=[[],[]];
    function choose(i,t,sum){
      if(t.length===s){colors[sum%2].push(t.slice());return}
      for(let j=i;j<=D-(s-t.length)+1;j++){t.push(j);choose(j+1,t,sum+j);t.pop()}
    }
    choose(0,[],0);
    const n=Math.min(cap,colors[0].length,colors[1].length);
    const [A,B]=colors.map(v=>Array.from({length:n},(_,i)=>v[Math.floor(i*v.length/n)]));
    const ca=A.map(a=>Array.from({length:D+1},(_,j)=>a.includes(j)?1:0)),cb=B.map(b=>Array.from({length:D+1},(_,j)=>b.includes(j)?1:0));
    const sigs=[], spans=[], formal=new Set(), byB=Array.from({length:n},()=>new Map());
    let maxFA=0,maxFB=0,minFA=Infinity;
    for(let i=0;i<n;i++){
      const row=new Map(),si=[],sp=new Uint8Array(n);
      for(let j=0;j<n;j++){
        const h=ca[i].map((v,k)=>v-cb[j][k]),w=[];
        for(let k=0;k<=D;k++)if(h[k])w.push(k);
        const c=Array(D+1).fill(0);
        for(let p=0;p<w.length;p++)for(let q=p;q<w.length;q++)c[w[q]-w[p]]+=h[w[p]]*h[w[q]];
        const key=c.join(",");
        const span=w[w.length-1]-w[0];assert(c[span]===1||c[span]===-1,"extremal coefficient");
        sp[j]=span;si.push(key);formal.add(key);
        maxFA=Math.max(maxFA,bump(row,key));maxFB=Math.max(maxFB,bump(byB[j],key));
      }
      minFA=Math.min(minFA,row.size);sigs.push(si);spans.push(sp);
    }
    const angles=[];
    for(const factors of groups){
      const gamma=factors.reduce((z,g)=>mul(z,g.map(BigInt)),[1n,0n]),gb=[gamma[0],-gamma[1]],P=norm(gamma),selected=factors.map(g=>BigInt(g[0]*g[0]+g[1]*g[1]));
      function ev(c){
        let h=[0n,0n],w=[1n,0n];
        for(let j=D;j>=0;j--){h=mul(h,gamma);if(c[j])h=[h[0]+w[0],h[1]+w[1]];w=mul(w,gb)}
        return h;
      }
      const aa=ca.map(ev),bb=cb.map(ev);
      assert(new Set(aa.concat(bb).map(p=>p.join(","))).size===2*n,"distinct points");
      let radius=0n;
      for(const p of aa.concat(bb))if(norm(p)>radius)radius=norm(p);
      const divisor=2n*gamma[1],simNorm=divisor*divisor;
      assert(divisor!==0n,"nonreal angle");
      for(const p of aa.concat(bb)){assert((p[0]-aa[0][0])%divisor===0n&&(p[1]-aa[0][1])%divisor===0n,"common Gaussian similarity")}
      const labels=new Map(),countsB=Array.from({length:n},()=>new Map()),exceptionLabels=new Set();
      let gg=0n,maxA=0,maxB=0,minA=Infinity,merging=0,first=null,checks=0,sharp=0;
      for(let i=0;i<n;i++){
        const row=new Map();
        for(let j=0;j<n;j++){
          const L=norm([aa[i][0]-bb[j][0],aa[i][1]-bb[j][1]]);assert(L>0n,"zero edge");
          gg=gcd(gg,L);
          for(const p of selected){
            let x=L,e=0;while(x%p===0n){x/=p;e++}
            assert(e===D-spans[i][j],"prime valuation");checks++;
          }
          const sig=sigs[i][j],rec=labels.get(L);
          if(!rec)labels.set(L,[sig,i,j]);
          else if(rec[0]!==sig){
            merging++;exceptionLabels.add(L);
            const u=rec[0].split(",").map(Number),v=sig.split(",").map(Number);
            let k=D;while(u[k]===v[k])k--;
            const span=spans[i][j];assert(spans[rec[1]][rec[2]]===span,"span equality");
            assert(BigInt(Math.abs(u[k]-v[k]))%P===0n,"outer coefficient divisible");
            assert(2n*BigInt(span-k+1)>=P,"outer-lag bound");
            if(span-k===Math.ceil(Number(P)/2)-1)sharp++;
            if(first===null)first={a:A[rec[1]],b:B[rec[2]],a2:A[i],b2:B[j],label:L.toString(),sig1:u,sig2:v,span,first_discrepancy:k,outer_depth:span-k};
          }
          maxA=Math.max(maxA,bump(row,L));maxB=Math.max(maxB,bump(countsB[j],L));
        }
        minA=Math.min(minA,row.size);
      }
      assert(gg===simNorm,"primitive normalization gcd");
      assert(P<=BigInt(4*s)||labels.size===formal.size,"large P decoder");
      const subperiod=radius<P**BigInt(2*D);
      assert(subperiod,"raw radius");
      angles.push({factors,P:Number(P),K:labels.size,maxfiberA:maxA,maxfiberB:maxB,minPinnedDistinctA:minA,gcd:gg.toString(),normalized_gcd:"1",subperiod,merging_edges:merging,exception_labels:exceptionLabels.size,sharp_outer_merging_edges:sharp,prime_valuation_checks:checks,first_merge:first});
    }
    out.push({D,s,n,edges:n*n,formal_K:formal.size,formal_maxfiberA:maxFA,formal_maxfiberB:maxFB,formal_minPinnedDistinctA:minFA,angles});
  }
  return out;
}
console.log(JSON.stringify(sparseReplay(),null,2));
