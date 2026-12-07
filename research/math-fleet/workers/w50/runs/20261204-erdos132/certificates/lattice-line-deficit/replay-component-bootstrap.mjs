import {run} from "./replay-bounded-rank.mjs";

function audit(samples) {
  const totals={cases:0,sites:0,charts:0,paletteComponents:0,merges:0,
    reflectedMerges:0,relativeSignFlips:0,testedFactorPairs:0,activeComponents:0,
    largeSites:0,smallSites:0,smallSmallEdges:0,isolatedStrongFrequent:0,
    isolatedHorizontalFrequent:0,maxComponentCharts:0};
  const inspect=({sites,parts,partFor,word,evaluate,width,M,n,add,sub,mul,scaled,sq,same,key,check})=>{
    const W=(6*n+2)*M;
    const charts=[],pairLookup=new Map(),collisions=new Map(),global=new Map();
    const count=(map,k)=>map.set(k,(map.get(k)||0)+1);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const [a,b]=partFor[i]<=partFor[j]?[i,j]:[j,i];
      const p=partFor[a],q=partFor[b],k=p+":"+q;
      if(!pairLookup.has(k)){
        pairLookup.set(k,charts.length);
        charts.push({p,q,v:Math.abs(parts[p].h-parts[q].h),c:sub(parts[q].base,parts[p].base),lengths:new Map(),adj:[]});
      }
      const C=charts[pairLookup.get(k)],z=sub(sites[b].x,sites[a].x),w=sub(word[b],word[a]);
      const d2=add(sq(z),[C.v*C.v,0]);
      check(same(z,add(C.c,evaluate(w)))&&width(w)<=2*W,"initial chart");
      C.lengths.set(key(d2),{z,w});count(global,key(d2));
    }
    for(let q=0;q<charts.length;q++){
      const C=charts[q];
      for(const [l,{z,w}] of C.lengths) {
        const tag=C.v+":"+l,hit=collisions.get(tag);
        if(!hit){collisions.set(tag,{q,z,w});continue;}
        const orient=same(z,hit.z)?1:-1;
        check(same(z,scaled(orient,hit.z)),"same-gap offsets determine a sign");
        const shift=sub(scaled(orient,hit.w),w);
        check(same(C.c,add(scaled(orient,charts[hit.q].c),evaluate(shift))),"witnessed chart merging");
        charts[hit.q].adj.push([q,orient,shift]);C.adj.push([hit.q,orient,scaled(-orient,shift)]);
      }
    }
    const owner=Array(charts.length).fill(-1),fold=[],err=[],comps=[];
    for(let q=0;q<charts.length;q++){
      if(owner[q]>=0)continue;
      const cid=comps.length,start=charts[q],C={v:start.v,c:start.c,nodes:[q],lengths:new Map(),size:0};
      comps.push(C);owner[q]=cid;fold[q]=1;err[q]=[0,0];
      for(let k=0;k<C.nodes.length;k++){
        const u=C.nodes[k],U=charts[u];C.size=Math.max(C.size,parts[U.p].count,parts[U.q].count);
        for(const [v,orient,shift] of U.adj){
          if(owner[v]>=0)continue;
          owner[v]=cid;C.nodes.push(v);fold[v]=orient*fold[u];
          err[v]=add(scaled(orient,err[u]),shift);
          check(width(err[v])<=4*charts.length*W&&same(charts[v].c,add(scaled(fold[v],C.c),evaluate(err[v]))),"chart tree word");
          totals.merges++;if(orient<0)totals.reflectedMerges++;
        }
      }
      for(const u of C.nodes){
        totals.relativeSignFlips+=fold[u]<0;
        for(const [l,{z,w}]of charts[u].lengths){
          const signed=scaled(fold[u],z),e=scaled(fold[u],add(err[u],w));
          check(width(e)<=(4*charts.length+2)*W&&same(signed,add(C.c,evaluate(e))),"single-translate component");
          C.lengths.set(l,signed);
        }
      }
      totals.maxComponentCharts=Math.max(totals.maxComponentCharts,C.nodes.length);
    }
    const threshold=Math.max(4,Math.floor(Math.sqrt(n)));
    const active=comps.filter(C=>C.size>=threshold),largeSites=parts.reduce((a,c)=>a+(c.count>=threshold?c.count:0),0),small=n-largeSites;
    const activeCount=new Map(), inHorizontal=new Set(),uniqueStrong=new Set();
    for(const C of active){check(2*C.lengths.size>=threshold,"active chart mass");for(const l of C.lengths.keys())count(activeCount,l)}
    let H=1;
    for(let i=0;i<comps.length;i++)for(let j=0;j<i;j++){
      const A=comps[i],B=comps[j],factors=new Set();let common=0;
      for(const [l,x] of A.lengths)if(B.lengths.has(l)){
        const y=B.lengths.get(l);
        check(A.v!==B.v,"disjoint components at equal height gap");
        const a=sub(x,y),b=add(x,y);
        check(same(mul(a,b),[B.v*B.v-A.v*A.v,0]),"component intersection factorization");
        factors.add(key(a)+":"+key(b));common++;
      }
      check(common===factors.size,"one distinct chosen factorization per value");
      totals.testedFactorPairs+=common;H=Math.max(H,common);
    }
    const w=new Map();for(const s of sites)count(w,s.h);
    const u=active.reduce((a,C)=>a+C.lengths.size,0),overlap=[...activeCount.values()].reduce((a,b)=>a+b-1,0);
    check(overlap<=H*active.length*(active.length-1)/2,"overlapping active values");
    for(const C of active){
      let p=0;
      if(C.v>0)for(const [y,m]of w)p+=Math.min(m,w.get(y+C.v)||0);
      for(const l of C.lengths.keys())if(activeCount.get(l)===1&&global.get(l)>n){
        if(C.v===0)inHorizontal.add(l);
        else if(4*p<=n)uniqueStrong.add(l); // strong threshold eta=1/4.
      }
    }
    const horizontals=inHorizontal.size,P=horizontals,smallEdges=small*(small-1)/2;
    check(P*P<=2*smallEdges&&uniqueStrong.size*n<=2*smallEdges,"isolated exceptional frequency mass");
    check(global.size>=largeSites-1-overlap,"large-site layer count");
    totals.cases++;totals.sites+=n;totals.charts+=charts.length;totals.paletteComponents+=comps.length;
    totals.activeComponents+=active.length;totals.largeSites+=largeSites;totals.smallSites+=small;
    totals.smallSmallEdges+=smallEdges;totals.isolatedStrongFrequent+=uniqueStrong.size;totals.isolatedHorizontalFrequent+=P;
  };
  samples(inspect);
  return totals;
}

console.log(JSON.stringify(audit(run), null, 2));
