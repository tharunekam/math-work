function checkReturnPrices(){
  let models=0,coveredSquares=0,pricedEdges=0,positiveModels=0,priceTests=0;
  const weights=[[1,2,5,11,3,7,13],[3,1,8,4,1,9,2],[9,3,1,2,7,4,5],[1,1,1,1,1,1,1]];
  const prices=[[1,1],[2,7],[6,1],[0,3]];
  for(const [na,nb] of [[2,2],[2,3],[3,2],[3,3]]){
    const n=na+nb,ids=Array.from({length:n},(_,i)=>i);
    for(let word=0;word<2**(na*nb);word++){
      const arcs=Array.from({length:n},()=>Array(n).fill(false));
      for(let i=0;i<na;i++)for(let j=0;j<nb;j++){
        const d=!!(word&(1<<(i*nb+j)));arcs[i][na+j]=d;arcs[na+j][i]=!d;
      }
      const squares=new Map(),ret=[];
      for(const a of ids)for(const d of ids)if(arcs[a][d]){
        const path=[];for(const w of ids)if(arcs[d][w])for(const b of ids)if(arcs[w][b]&&arcs[b][a]){
          path.push([w,b]);const vs=[a,d,w,b].sort((x,y)=>x-y), key=vs.join(',');
          if(!squares.has(key))squares.set(key,vs.map(v=>vs.filter(t=>t!==v)));
        }
        ret.push({a,d,path});
      }
      for(const p of weights)for(let seed=0;seed<3;seed++){
        const faces=new Map();
        for(const choices of squares.values()){
          if(choices.some(c=>faces.has(c.join(','))))continue;
          const ranked=choices.slice().sort((x,y)=>{
            const id=v=>v.reduce((s,i)=>s*9+i+1,0);
            if(seed===0)return x.reduce((s,i)=>s*p[i],1)-y.reduce((s,i)=>s*p[i],1)||id(x)-id(y);
            return (id(x)*(seed===1?17:73)%43)-(id(y)*(seed===1?17:73)%43)||id(x)-id(y);
          });
          faces.set(ranked[0].join(','),ranked[0]);
        }
        const g=Array(n).fill(0),M=[0,0];
        for(const tri of faces.values()){
          const kind=tri.filter(v=>v<na).length===2?0:1;M[kind]+=tri.reduce((s,v)=>s*p[v],1);
          for(const v of tri)g[v]+=tri.filter(u=>u!==v).reduce((s,u)=>s*p[u],1);
        }
        let some=false;models++;coveredSquares+=squares.size;
        for(const price of prices){
          const localIn=Array(n).fill(0),localOut=Array(n).fill(0),sum=[0,0],seen=[new Set(),new Set()];
          for(const {a,d,path} of ret){
            const side=a<na?0:1;let best=0,chosen=[];
            for(const [w,b]of path){
              if(p[w]*p[b]<=Math.max(g[a],g[d]))continue;
              const q=Math.min(price[side]*p[w],price[1-side]*p[b]);if(q<=best)continue;
              best=q;chosen=[w,b];
            }
            if(!best)continue;
            const [w,b]=chosen,key=v=>[a,d,v].sort((i,j)=>i-j).join(',');
            const take=faces.has(key(w))?key(w):key(b);
            if(!faces.has(take)||seen[side].has(take))throw Error('noninjective or uncovered charge');
            seen[side].add(take);sum[side]+=p[a]*p[d]*best;
            if(price[0]===1&&price[1]===1){
              localIn[d]+=p[a]*best;localOut[a]+=p[d]*best;pricedEdges++;some=true;
            }
          }
          const upper=price[0]*M[0]+price[1]*M[1];if(sum.some(v=>v>upper))throw Error('directional price failed');
          if(localIn.some((v,i)=>v>g[i]||localOut[i]>g[i]))throw Error('vertex price failed');
          priceTests++;
        }
        if(some)positiveModels++;
      }
    }
  }
  if(!pricedEdges)throw Error('missing positive controls');
  return {models,coveredSquares,priceTests,positiveModels,pricedEdges};
}
const fs=require('node:fs'),path=require('node:path');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'return-prices.json'),'utf8'));
const result=checkReturnPrices();
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error('receipt mismatch');
console.log(JSON.stringify(result));
