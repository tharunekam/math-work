function compute(q,poly,den) {
  const V=q*q-1,L=Math.floor(V/den),pw=new Uint32Array(V);
  function assert(x,msg){if(!x)throw Error(msg);}
  let x=1;
  for(let i=0;i<V;i++){pw[i]=x;x<<=1;if(x&(V+1))x^=poly;assert(x!==1||i===V-1,"premature cycle");}
  assert(x===1,"field cycle");
  const D=[];for(let i=0;i<V;i++)if((pw[i]^pw[(q*i)%V])===1)D.push(i);
  const E=D.map(x=>5*x%V).sort((a,b)=>a-b);
  assert(D.length===q&&new Set(E).size===q,"chart");
  const rows=Array(L+1);
  for(let side=0;side<2;side++){const A=side?E:D;for(let i=0;i<q;i++)for(let j=0;j<q;j++){
    const r=(A[i]-A[j]+V)%V;
    if(!r||r>L)continue;
    if(!side){assert(!rows[r],"duplicate D");rows[r]=[i,j];}
    else{assert(rows[r]?.length===2,"duplicate or absent E");rows[r].push(i,j);}
  }}
  let n=0;
  for(let r=1;r<=L;r++){assert(!!rows[r]===(r%(q+1)!==0),"support");if(rows[r]){assert(rows[r].length===4,"row length");n++;}}
  const lex=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2];
  const sets=[];
  for(let typ of [-1,1]){
    const groups=new Map();
    for(let r=1;r<=L;r++)if(rows[r]){const [i,j,k,l]=rows[r];const t=typ<0?(D[i]-E[k]+V)%V:(D[i]+E[l])%V;
      assert(t===(typ<0?(D[j]-E[l]+V)%V:(D[j]+E[k])%V),"fiber");
      if(!groups.has(t))groups.set(t,[]);groups.get(t).push(r);
    }
    const tri=[];
    for(const g of groups.values()){
      for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++)for(let k=j+1;k<g.length;k++){
        const rs=[g[i],g[j],g[k]];const count=new Set();
        for(const r of rs){let [a,b,c,d]=rows[r];for(let z of [a,b,q+c,q+d]){if(count.has(z))count.delete(z);else count.add(z);}}
        if(count.size===0)tri.push(rs);
      }
    }
    tri.sort(lex);sets.push(tri);
  }
  const all=[...new Map(sets.flat().map(t=>[t.join(","),t])).values()].sort(lex),counts=new Uint32Array(L+1);
  for(const t of all)for(const r of t)counts[r]++;
  const score=t=>counts[t[0]]+counts[t[1]]+counts[t[2]];
  all.sort((a,b)=>score(a)-score(b)||lex(a,b));
  const used=new Uint8Array(L+1),circuits=[];
  for(const t of all)if(t.every(r=>!used[r])){circuits.push(t);for(const r of t)used[r]=1;}
  // Independent geometric replay: the cut events for a short triangle are precisely
  // the short covering arc, not a union assembled from its three edge intervals.
  const degree=new Uint32Array(2*q);
  const events=[new Int32Array(V+1),new Int32Array(V+1)];
  function mark(ev,start,len){const end=start+len;ev[start]++;if(end<=V)ev[end]--;else{ev[V]--;ev[0]++;ev[end-V]--;}}
  const seen=new Set();
  for(const t of circuits){
    assert(t.length===3,"odd");const odd=new Set(),labs=new Set();
    for(const r of t){assert(!seen.has(r)&&r>0&&r<=L,"disjoint");seen.add(r);
      const [i,j,k,l]=rows[r];
      for(const z of [i,j,q+k,q+l]){labs.add(z);if(odd.has(z))odd.delete(z);else odd.add(z);}
    }
    assert(odd.size===0&&labs.size===6,"even incidences");
    for(const z of labs)degree[z]++;
    for(let side=0;side<2;side++){
      const A=side?E:D;const a=[...labs].filter(z=>side?z>=q:z<q).map(z=>A[z-(side?q:0)]).sort((x,y)=>x-y);
      assert(a.length===3,"triangle vertices");
      const gaps=[a[1]-a[0],a[2]-a[1],V+a[0]-a[2]];
      const k=gaps.indexOf(Math.max(...gaps)),span=V-gaps[k];assert(span<=L,"short arc");
      mark(events[side],(V-a[k])%V,span);
    }
  }
  const maxima=events.map(ev=>{let current=0,max=0,at=0;for(let i=0;i<V;i++){current+=ev[i];if(current>max){max=current;at=i;}}assert(current+ev[V]===0,"event balance");return [max,at];});
  let delta=0;for(let x of degree)delta=Math.max(delta,x);
  const clean=Math.max(0,circuits.length-2*maxima[0][0]-2*maxima[1][0]);
  return {certificate:{q,poly:"0x"+poly.toString(16),V,L,circuits},summary:{q,den,L,rows:n,minus:sets[0].length,plus:sets[1].length,packed:circuits.length,max_D:maxima[0][0],argmax_D:maxima[0][1],max_E:maxima[1][0],argmax_E:maxima[1][1],max_label_degree:delta,clean,uniform_missing_scale:L*L/(2*V)}};
}
const q=Number(process.argv[2]||2048); const poly={32:0x409,128:0x402b,512:0x40027,2048:0x400003}[q]; if(!poly) throw Error("unsupported field"); const den=Number(process.argv[3]||64); const out=compute(q,poly,den); if(process.argv[4]==="certificate") console.log(JSON.stringify(out.certificate)); else console.log(JSON.stringify(out.summary));
