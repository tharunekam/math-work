/** Completely independent integral-coordinate scan on small rectangular instances.
 * For half the inputs a real rectangular dissection is guaranteed by cuts.
 */
export function checkPrecedence(precedencePacking,library) {
  let seed=0x581823,positive=0,negative=0,nodes=0,models=0;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
  function possible(S,boxes){
    const pieces=boxes.slice().sort((a,b)=>b[1]*b[2]-a[1]*a[2]),rows=Array(S).fill(0);
    if(pieces.reduce((s,p)=>s+p[1]*p[2],0)>S*S)return false;
    function go(i){
      nodes++;if(i===pieces.length)return true;
      const [,u,v]=pieces[i];
      for(const [w,h] of u===v?[[u,v]]:[[u,v],[v,u]])for(let y=0;y+h<=S;y++)for(let x=0;x+w<=S;x++){
        const mask=((1<<w)-1)<<x;
        let valid=true;for(let t=y;t<y+h;t++)if(rows[t]&mask){valid=false;break;}
        if(!valid)continue;
        for(let t=y;t<y+h;t++)rows[t]|=mask;if(go(i+1))return true;for(let t=y;t<y+h;t++)rows[t]^=mask;
      }
      return false;
    }
    return go(0);
  }
  for(let trial=0;trial<460;trial++){
    const side=3+rnd(5);let items;
    if(trial%2===0){
      const split=[[side,side]],k=2+rnd(7);
      for(let step=0;step<k;step++){
        const index=rnd(split.length),[w,h]=split[index];
        const dims=[[w,h,false],[h,w,true]].filter(z=>z[0]>1);if(!dims.length)continue;
        const [a,b,rotate]=dims[rnd(dims.length)],t=1+rnd(a-1);
        split.splice(index,1,...[t,a-t].map(v=>rotate?[b,v]:[v,b]));
      }
      items=split.map(([w,h],i)=>[i,Math.min(w,h),Math.max(w,h)]);
    }else items=Array.from({length:2+rnd(5)},(_,i)=>{const a=1+rnd(side),b=1+rnd(side);return [i,Math.min(a,b),Math.max(a,b)];});
    const actual=precedencePacking(side,items,library,{maxModels:4000,limitMs:8000}),brute=possible(side,items);
    if(actual.status!==(brute?'SAT':'UNSAT'))throw Error('small ground truth mismatch '+JSON.stringify({side,items,actual,brute}));
    if(brute){
      const cells=Array.from({length:side},()=>Array(side).fill(0));positive++;
      for(const [id,x,y,w,h] of actual.tiles){
        if(x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==items[id][1]||Math.max(w,h)!==items[id][2])throw Error('invalid positive extent');
        for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j][i]++)throw Error('overlapping positive');
      }
    }else negative++;
    models+=actual.models;
  }
  return {tests:positive+negative,positive,negative,bruteNodes:nodes,precedenceModels:models};
}
