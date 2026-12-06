/** Two-axis inventory certificate. Across both axes of an S-square,
 * a w×h tile contributes width w exactly h times and width h exactly w
 * times. Every one of the 2S rows is an exact-width subset containing at
 * most one orientation per label. The numerical active-set calculation
 * proposes separating prices; only an exact integer replay rejects. */
function lineInventory(side,labels) {
  const n=labels.length,dim=2*n,W=side+1,total=2*side;
  const target=labels.flatMap(k=>[k+1,k]),mu=target.map(x=>x/total);
  const prev=new Float64Array(W),fresh=new Float64Array(W),choices=new Uint8Array(n*W);
  function cheapest(prices) {
    prev.fill(Infinity);prev[0]=0;
    for(let i=0;i<n;i++){const k=labels[i],a=prices[2*i],b=prices[2*i+1];
      for(let j=0;j<W;j++){let v=prev[j],flag=0;
        if(j>=k&&prev[j-k]+a<v){v=prev[j-k]+a;flag=1;}
        if(j>k&&prev[j-k-1]+b<v){v=prev[j-k-1]+b;flag=2;}
        fresh[j]=v;choices[i*W+j]=flag;}prev.set(fresh);}
    if(!Number.isFinite(prev[side]))return null;
    const row=[];let j=side;
    for(let i=n-1;i>=0;i--){const b=choices[i*W+j];if(b){row.push(2*i+b-1);j-=labels[i]+b-1;}}
    if(j!==0)throw Error('Invalid line recovery');return {cost:prev[side],row};
  }
  function verify(prices){
    if(prices.length!==dim||prices.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>10000000))throw Error('Invalid price');
    const p=cheapest(prices);if(!p)return {status:'no-width'};
    const actual=target.reduce((a,t,i)=>a+t*prices[i],0),required=total*p.cost;
    return {status:required>actual?'excluded':'unresolved',actual,required,minimum:p.cost,minimizingRow:p.row};
  }
  function affine(gram) {
    const m=gram.length,a=Array.from({length:m+1},(_,i)=>{
      const r=new Float64Array(m+2);
      if(i<m){r.set(gram[i]);r[m]=1;}else{r.fill(1,0,m);r[m+1]=1;}return r;});
    for(let i=0;i<=m;i++){
      let p=i;for(let j=i+1;j<=m;j++)if(Math.abs(a[j][i])>Math.abs(a[p][i]))p=j;
      if(Math.abs(a[p][i])<1e-12)return null;
      [a[i],a[p]]=[a[p],a[i]];const d=a[i][i];for(let c=i;c<m+2;c++)a[i][c]/=d;
      for(let j=0;j<=m;j++)if(j!==i){const q=a[j][i];if(q)for(let c=i;c<m+2;c++)a[j][c]-=q*a[i][c];}
    }
    return a.slice(0,m).map(r=>r[m+1]);
  }
  const normMu=mu.reduce((s,t)=>s+t*t,0);
  function solve(maxIterations=330){
    const zero=cheapest(Array(dim).fill(0));if(!zero)return {status:'no-width'};
    let points=[],coeff=[],gram=[],keys=new Set(),iterations=0;
    function append(row){
      const set=new Set(row),mean=row.reduce((s,i)=>s+mu[i],0),p={row,mean,key:row.join('/')};
      const g=points.map(q=>q.row.reduce((s,i)=>s+Number(set.has(i)),0)-q.mean-mean+normMu);
      for(let i=0;i<points.length;i++)gram[i].push(g[i]);
      g.push(row.length-2*mean+normMu);gram.push(g);points.push(p);coeff.push(0);keys.add(p.key);
    }
    function removeSmall(){
      const ids=coeff.map((v,i)=>v>1e-11?i:-1).filter(i=>i>=0);
      points=ids.map(i=>points[i]);coeff=ids.map(i=>coeff[i]);gram=ids.map(i=>ids.map(j=>gram[i][j]));
      keys=new Set(points.map(p=>p.key));
    }
    append(zero.row);coeff[0]=1;let norm=Infinity;
    for(iterations=0;iterations<maxIterations;iterations++){
      const d=mu.map(t=>-t);for(let i=0;i<points.length;i++)for(const j of points[i].row)d[j]+=coeff[i];
      norm=Math.max(...d.map(Math.abs));if(norm<3e-9)break;
      const p=cheapest(d),offset=mu.reduce((s,v,i)=>s+v*d[i],0);
      if(p.cost>offset+1e-11){
        const scale=10000000/norm,prices=d.map(v=>Math.round(v*scale)),test=verify(prices);
        if(test.status==='excluded')return {...test,prices,iterations};
      }
      if(keys.has(p.row.join('/')))break;append(p.row);
      for(let j=0;j<=dim+2;j++){
        const a=affine(gram);if(!a)return {status:'unresolved',reason:'dependent active rows',iterations,norm};
        if(a.every(v=>v>=-1e-12)){coeff=a.map(v=>Math.max(0,v));removeSmall();break;}
        let theta=1;for(let i=0;i<a.length;i++)if(a[i]<0)theta=Math.min(theta,coeff[i]/(coeff[i]-a[i]));
        coeff=coeff.map((v,i)=>v+theta*(a[i]-v));removeSmall();
      }
    }
    return {status:norm<3e-9?'numerical fractional mix':'unresolved',iterations,norm,
            mixture:points.map((p,i)=>[p.row,coeff[i]])};
  }
  return {target,cheapest,verify,solve};
}
export {lineInventory};