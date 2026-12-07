export function emitPages(model, table) {
  const K=table.limit, n=model.n, p=model.prime;
  const mod=x => (x%p+p)%p;
  const pack=(x,y) => mod(x)+p*mod(y);
  const add=(u,v) => pack(u%p+v%p,Math.floor(u/p)+Math.floor(v/p));
  const sub=(u,v) => pack(u%p-v%p,Math.floor(u/p)-Math.floor(v/p));
  const mul=(u,v) => {
    const a=u%p, b=Math.floor(u/p), c=v%p, d=Math.floor(v/p);
    return pack(a*c+model.nonresidue*b*d, a*d+b*c);
  };
  const squared=([a,u],[b,v]) => sub(add(mul(u,u),mul(v,v)),
       mul(mul(u,v),model.phases[(a-b+2*n)%(2*n)]));
  const array=xs=>"#["+xs.join(",")+"]";
  const list=xs=>"["+xs.join(",")+"]";
  const site=([a,b])=>"⟨"+a+","+b+"⟩";
  const out={};
  out["AxialModel"+n]=
    "import AxialPaletteCore\n\nnamespace Erdos132.AxialPalette\n"+
    "def model"+n+" : Model := ⟨"+p+","+model.nonresidue+","+
      array(model.phases)+","+list(model.old)+"⟩\nend Erdos132.AxialPalette\n";
  const chosen=table.charts.map((group,i)=>({group,i})).filter(({group})=>group.support.length>K);
  const chunk=8;
  for(let start=0;start<chosen.length;start+=chunk) {
    const page=String(start/chunk).padStart(2,"0");
    const name="AxialGraphs"+n+"Page"+page;
    const lines=["import AxialModel"+n,"","namespace Erdos132.AxialPalette."+name,
                 "set_option maxRecDepth 100000","set_option maxHeartbeats 0",""];
    const audit=[];
    for(const {group,i} of chosen.slice(start,start+chunk)) {
      const key="g"+i, vertices=group.support.map(h=>model.sites[h]);
      const distances=vertices.map(u=>vertices.map(v=>squared(u,v)));
      const masks=new Set([...group.row,...model.old]);
      const all=vertices.map((_,j)=>j);
      function encode(node,V,extra) {
        if(node.colors!==undefined) {
          const colors=vertices.map(()=>0);
          if(V.length!==node.colors.length)throw Error("invalid color pool");
          for(let j=0;j<V.length;j++)colors[V[j]]=node.colors[j];
          return "(.paint "+array(colors)+")";
        }
        const pin=node.pin, others=V.filter(v=>v!==pin);
        const neighbours=others.filter(v=>masks.has(distances[pin][v])||distances[pin][v]===extra);
        return "(.split "+pin+" "+encode(node.excluded,others,extra)+" "+
              encode(node.included,neighbours,extra)+")";
      }
      const trials=group.charts.map(t=>"⟨"+t.extra+","+encode(t.proof,all,t.extra)+"⟩");
      lines.push("def "+key+" : Group := ⟨"+list(group.row)+","+
        array(vertices.map(site))+","+list(trials)+"⟩",
        "private def "+key+"matrix : Matrix := "+array(distances.map(array)),
        "private theorem "+key+"source : model"+n+".distances "+key+".points = "+
          key+"matrix := by decide +kernel",
        "private theorem "+key+"colors : trialsPass model"+n+" "+key+".row "+key+
          "matrix "+K+" "+key+".trials = true := by decide +kernel",
        "theorem "+key+"_checked : groupPass model"+n+" "+K+" "+key+" = true := by",
        "  simpa only [groupPass,"+key+"source] using "+key+"colors","");
      audit.push("#print axioms "+key+"_checked");
    }
    lines.push(...audit,"","end Erdos132.AxialPalette."+name,"");
    out[name]=lines.join("\n");
  }
  return out;
}
