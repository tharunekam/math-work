import {pathToFileURL} from "node:url";

export function booleanGridExamples() {
  function paley(n) {
    const squares=new Set(Array.from({length:n-1},(_,i)=>((i+1)*(i+1))%n));
    return (a,b)=>a!==b&&squares.has((a-b+n)%n)?1:0;
  }
  function cliques(n,r,c,g) {
    const out=[];
    function rec(S,start) {
      if(S.length===r) {out.push(S.slice());return;}
      for(let i=start;i<n;i++)if(S.every(j=>g(i,j)===c)){S.push(i);rec(S,i+1);S.pop();}
    }
    rec([],0);return out;
  }
  function sets(all,m) {
    const found=[],used=new Set();
    function rec(b) {
      if(found.length===m)return true;
      for(let i=b;i<all.length;i++)if(all[i].every(x=>!used.has(x))) {
        found.push(all[i]);for(const v of all[i])used.add(v);
        if(rec(i+1))return true;
        for(const v of all[i])used.delete(v);found.pop();
      }
      return false;
    }
    if(!rec(0))throw Error("insufficient disjoint cliques");
    return found;
  }
  function exactSmall(n,edge,c) {
    let best=[];
    function explore(S,cand) {
      if(S.length>best.length)best=S.slice();
      while(S.length+cand.length>best.length) {
        const v=cand.pop();
        const next=cand.filter(w=>edge(v,w)===c);
        S.push(v);explore(S,next);S.pop();
      }
    }
    explore([],Array.from({length:n*n},(_,i)=>i));return best;
  }
  const rows=[];
  for(const [k,n] of [[3,5],[4,17]]) {
    const g=paley(n),small=k-1, catalog=[0,1].map(c=>cliques(n,small,c,g));
    if([0,1].some(c=>cliques(n,k,c,g).length))throw Error("seed contains a forbidden clique");
    const block=[0,1].map(c=>sets(catalog[c],small));
    for(let mask=0;mask<16;mask++) {
      const f=(a,b)=>(mask>>(2*a+b))&1;
      const edge=(p,q)=>{const i=Math.floor(p/n),j=p%n,x=Math.floor(q/n),y=q%n;
        return i===x?g(j,y):j===y?g(i,x):f(g(i,x),g(j,y));};
      let c,points;
      if(f(0,0)===0||f(1,1)===1){
        c=f(0,0)===0?0:1;const a=catalog[c][0];points=a.flatMap(i=>a.map(j=>i*n+j));
      }else if(f(0,1)===1){
        c=1;const a=catalog[0][0];points=a.flatMap((x,i)=>block[c][i].map(j=>x*n+j));
      }else{
        c=0;const a=catalog[1][0];points=a.flatMap((x,i)=>block[c][i].map(j=>j*n+x));
      }
      if(points.length!==small*small||new Set(points).size!==points.length||
         points.some((x,i)=>points.slice(0,i).some(y=>edge(x,y)!==c)))throw Error("invalid grid certificate");
      const row={k,side:n,truth_table:mask,forced_color:c,witness:points};
      if(k===3){row.exact_max=[0,1].map(color=>exactSmall(n,edge,color));}
      rows.push(row);
    }
  }
  return {bit_order:"output at (a,b) is bit 2a+b, true=Paley quadratic-residue edges",
    small_seed:"Paley(5) = C5, both colors triangle-free",
    larger_seed:"Paley(17), both colors K4-free, each contains three disjoint triangles",
    rows};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.stdout.write(JSON.stringify(booleanGridExamples(),null,2)+"\n");
}
