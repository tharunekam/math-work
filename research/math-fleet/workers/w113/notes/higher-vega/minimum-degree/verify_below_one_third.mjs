// Integer checks of the physical rounding and cut estimates used below one third.
// A kernel is a simple graph on the m physical sites; w stores positive integer masses.
function replay() {
  const check = (p, name) => { if (!p) throw Error(name); };
  const sum = x => x.reduce((a,b)=>a+b,0);
  const compatible = (a,b) => [1,4].includes((a-b+5)%5);
  const edgeCost = (edges,w) => edges.reduce((n,[u,v])=>n+w[u]*w[v],0);
  function betaNumerator(edges,w) {
    // Site capacities 2w, target sum(w); denominator 4*sum(w)^2.
    const target=sum(w), cap=w.map(x=>2*x);
    let best=Infinity;
    for(let mask=0;mask<(1<<w.length);mask++) {
      const x=cap.map((q,i)=>mask>>i&1?q:0), left=target-sum(x);
      if(left<0) continue;
      if(left===0) best=Math.min(best,edgeCost(edges,x));
      for(let j=0;j<w.length;j++) if(!x[j]&&left>0&&left<=cap[j]) {
        x[j]=left; best=Math.min(best,edgeCost(edges,x)); x[j]=0;
      }
    }
    return best;
  }
  function deficitNumerator(edges,w) {
    const degree=w.map(()=>0), m=sum(w);
    for(const [u,v] of edges) {degree[u]+=w[v];degree[v]+=w[u];}
    return w.reduce((n,q,i)=>n+q*Math.max(0,m-3*degree[i]),0);
  }
  function cutNumerator(e,f,w) {
    const a=w.map(()=>w.map(()=>0));
    for(const [edges,sgn] of [[e,1],[f,-1]]) for(const [u,v] of edges) {
      a[u][v]+=sgn*w[u]*w[v];a[v][u]+=sgn*w[u]*w[v];
    }
    let best=0;
    for(let s=0;s<(1<<w.length);s++) {
      // Once a left set is fixed, the optimum right set is a column sign class.
      const y=w.map((_,j)=>sum(a.map((row,i)=>s>>i&1?row[j]:0)));
      best=Math.max(best,sum(y.map(v=>Math.max(v,0))),sum(y.map(v=>Math.max(-v,0))));
    }
    return best;
  }
  const output={graphs:0,weightedComparisons:0,originalEdges:0,colourAssignments:0,
                strictRoundingImprovements:0,balancedCycleCases:0};
  let seed=113;
  function draw(m){seed=(seed*48271)%2147483647;return seed%m;}
  for(let n=1;n<=5;n++) {
    const pairs=[];
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) pairs.push([i,j]);
    const triFree=[];
    for(let mask=0;mask<(1<<pairs.length);mask++) {
      const e=pairs.filter((_,i)=>mask>>i&1);
      const adj=Array.from({length:n},()=>Array(n).fill(false));
      for(const [i,j] of e) adj[i][j]=adj[j][i]=true;
      if(e.some(([i,j])=>adj[i].some((b,k)=>b&&adj[j][k])))continue;
      triFree.push(e);
    }
    output.graphs+=triFree.length;
    for(let i=0;i<triFree.length;i++) for(let repeat=0;repeat<4;repeat++){
      const e=triFree[i], f=triFree[draw(triFree.length)], w=Array.from({length:n},()=>1+draw(6));
      const cut=cutNumerator(e,f,w);
      check(Math.abs(betaNumerator(e,w)-betaNumerator(f,w))<=2*cut,'half cut bound');
      check(Math.abs(deficitNumerator(e,w)-deficitNumerator(f,w))<=3*cut,'deficit cut bound');
      const c=w.map(()=>{const a=draw(5);return [a,(a+1+draw(4))%5];});
      // First colour has probability 1/4, second 3/4.
      let product16=0, weighted=0, best=Infinity;
      for(const [u,v] of e) for(let a=0;a<2;a++) for(let b=0;b<2;b++)
        if(!compatible(c[u][a],c[v][b]))product16+=w[u]*w[v]*(1+2*a)*(1+2*b);
      for(let mask=0;mask<(1<<n);mask++){
        const p=c.map((row,i)=>row[mask>>i&1]);
        const cost=e.reduce((a,[u,v])=>a+(compatible(p[u],p[v])?0:w[u]*w[v]),0);
        let multiplicity=1;
        for(let j=0;j<n;j++)if(mask>>j&1)multiplicity*=3;
        weighted+=multiplicity*cost;best=Math.min(best,cost);output.colourAssignments++;
      }
      check(16*weighted===product16*(4**n),'coupled edge mass');
      check(16*best<=product16,'honest physical colouring');
      output.strictRoundingImprovements+=Number(16*best<product16);
      output.weightedComparisons++;output.originalEdges+=e.length;
    }
  }
  const c5=[[0,1],[1,2],[2,3],[3,4],[0,4]];
  for(let p=1;p<=35;p++){
    const w=Array(5).fill(p);
    check(50*betaNumerator(c5,w)===4*sum(w)**2,'balanced cycle');
    const floorCost=p*Math.floor(p/2);
    check((50*floorCost===sum(w)**2)===(p%2===0),'balanced discrete parity');
    output.balancedCycleCases++;
  }
  return output;
}
const result=replay();
console.log(JSON.stringify(result,null,2));
