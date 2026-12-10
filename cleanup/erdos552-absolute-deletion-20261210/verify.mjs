function audit(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const fields=[[5,[]],[7,[]],[11,[]],[13,[]],[17,[]],[19,[]],[23,[]],[29,[]],[31,[]],[37,[]],[41,[]],[3,[1,0]],[5,[2,0]],[3,[1,2,0]],[7,[1,0]]];
  // x^d + f[0]+f[1]x+...; x^3+2x+1 has no root in F_3.
  let stats={fields:0,graphs:0,ordinary:0,coset:0,vertices:0,neighborPairs:0,matchingDeletions:0,hubEdges:0,capacityChecks:0,cosetIdentities:0};
  for(const [p,f] of fields){
    const d=f.length||1,q=p**d,mod=x=>(x%p+p)%p;
    const digits=x=>{let a=[];for(let i=0;i<d;i++){a.push(x%p);x=Math.floor(x/p)}return a};
    const enc=a=>a.reduceRight((v,x)=>v*p+mod(x),0);
    const ds=Array.from({length:q},(_,i)=>digits(i));
    const plus=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>enc(ds[a].map((x,i)=>x+ds[b][i]))));
    const mult=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>{
      if(d===1)return mod(a*b);
      let c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]+=ds[a][i]*ds[b][j];
      for(let i=c.length-1;i>=d;i--)for(let j=0;j<d;j++)c[i-d+j]-=mod(c[i])*f[j];
      return enc(c.slice(0,d));
    }));
    const neg=Array.from({length:q},(_,x)=>plus[x].indexOf(0)),half=mult[2].indexOf(1);
    assert(half>0,"2 inverse");for(let x=1;x<q;x++)assert(mult[x].includes(1),"not a field");
    const S=new Set(Array.from({length:q-1},(_,i)=>neg[mult[half][mult[i+1][i+1]]]));
    assert(S.size===(q-1)/2,"square coset size");
    const pair=[];for(let x=1;x<q;x++)if(x<neg[x])pair.push([x,neg[x]]);
    pair.sort((a,b)=>Number(S.has(a[0]))+Number(S.has(a[1]))-Number(S.has(b[0]))-Number(S.has(b[1])));
    function graph(k,R,withZeroHub,kind){
      const s=R.size;
      let A=[0];
      for(let c=1;c<q;c++)if(!R.has(neg[mult[half][mult[c][c]]])&&A.length<k)A.push(c);
      assert(A.length===k,"eligible bases");
      const pts=[],idx=new Map();
      for(const a of A)for(let x=0;x<q;x++)if(a!==0||!R.has(x)){idx.set(a*q+x,pts.length);pts.push([a,x]);}
      const adj=pts.map(()=>new Set());
      function add(i,j){assert(i!==j&&!adj[i].has(j)&&!adj[j].has(i),"simple edge");adj[i].add(j);adj[j].add(i)}
      function del(i,j){assert(adj[i].delete(j)&&adj[j].delete(i),"present edge");stats.matchingDeletions++}
      for(let i=0;i<pts.length;i++){let [a,x]=pts[i];for(const b of A){let y=plus[mult[a][b]][neg[x]],j=idx.get(b*q+y);if(j!==undefined&&i<j)add(i,j);}}
      for(const a of A){
        if(a===0&&!withZeroHub){for(let x=0;x<q;x++)if(!R.has(x))assert(adj[idx.get(x)].size===k,"zero fiber regular");continue;}
        const u=mult[half][mult[a][a]],need=[];
        for(let x=0;x<q;x++){
          let i=idx.get(a*q+x);if(i===undefined)continue;
          assert(adj[i].size===k||adj[i].size===k-1,"initial degree");
          if(adj[i].size===k-1)need.push(i);
        }
        assert(need.length===(a===0?0:s+1),"exact deficits");
        let used=new Set(need);
        for(let x=0;x<q&&need.length<k;x++){
          let y=plus[mult[a][a]][neg[x]];
          if(x>=y)continue;
          let i=idx.get(a*q+x),j=idx.get(a*q+y);
          if(i===undefined||j===undefined||used.has(i)||used.has(j))continue;
          assert(adj[i].size===k&&adj[j].size===k,"repair endpoints");
          del(i,j);need.push(i,j);used.add(i);used.add(j);
        }
        assert(need.length===k,"matching capacity");
        const h=adj.length;adj.push(new Set());for(const i of need){add(h,i);stats.hubEdges++}
      }
      const n=adj.length;assert(n===k*q-s+k-(withZeroHub?0:1),"order");
      const seen=new Uint8Array(n*n);
      for(let i=0;i<n;i++){
        assert(adj[i].size===k&&!adj[i].has(i),"regular loopless");
        const vs=[...adj[i]].sort((a,b)=>a-b);
        for(const j of vs)assert(adj[j].has(i),"symmetry");
        for(let x=0;x<vs.length;x++)for(let y=x+1;y<vs.length;y++){
          const t=vs[x]*n+vs[y];assert(!seen[t],"C4");seen[t]=1;stats.neighborPairs++;
        }
      }
      stats.graphs++;stats[kind]++;stats.vertices+=n;
    }
    for(let k=4;k<q;k+=2){
      const cap=Math.min(k-1,q-k);
      // Exhaust q<=27. For larger fields use all k at the endpoints s=1, cap.
      for(let s=1;s<=cap;s+=2){
        if(q>27&&s!==1&&s!==cap)continue;
        const R=new Set([0,...pair.slice(0,(s-1)/2).flat()]);
        assert(R.size===s&&[...R].every(x=>R.has(neg[x])),"symmetric removal");
        const eligible=Array.from({length:q-1},(_,i)=>i+1).filter(c=>!R.has(neg[mult[half][mult[c][c]]])).length;
        const expected=q%4===3?q-s:q-1-Math.max(0,2*s-q-1);
        assert(eligible===expected&&eligible>=k-1,"eligibility formula");stats.capacityChecks++;
        graph(k,R,false,"ordinary");graph(k,R,true,"ordinary");
      }
      if(q%4===1){
        const R=new Set([0,...Array.from({length:q-1},(_,i)=>i+1).filter(x=>!S.has(x))]),s=R.size;
        const eps=S.has(1)?-1:1,expected=(q+1+2*eps)/4;
        for(let c=1;c<q;c++){
          const z=mult[c][c],num=[...R].filter(x=>R.has(plus[z][neg[x]])).length;
          assert(num===expected,"coset intersection");stats.cosetIdentities++;
        }
        if(k>=s+1&&4*k<=3*q-1+2*eps)graph(k,R,false,"coset");
      }
    }
    stats.fields++;
  }
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
