export function repairCoordinates(input, side, options={}) {
  const n=input.length, board=input.map(t=>t.slice()), weights=new Float64Array(n*n).fill(1);
  const slope=new Float64Array(side+2), collisions=new Float64Array(n);
  let randomState=options.seed??1;
  function random() {randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;return randomState/4294967296}
  const rand=n=>Math.floor(random()*n);
  function overlap(x,w,y,h){return Math.max(0,Math.min(x+w,y+h)-Math.max(x,y));}
  function rectOverlap(a,b){return overlap(a[1],a[3],b[1],b[3])*overlap(a[2],a[4],b[2],b[4]);}
  for(const t of board){
    t[1]=Math.max(0,Math.min(side-t[3],t[1]));t[2]=Math.max(0,Math.min(side-t[4],t[2]));
    if(Math.min(t[3],t[4])!==t[0]||Math.max(t[3],t[4])!==t[0]+1)throw Error("invalid tile");
  }
  function measure(){
    let area=0, weighted=0;collisions.fill(0);
    for(let i=0;i<n;i++) for(let j=0;j<i;j++){
      const a=rectOverlap(board[i],board[j]);area+=a;
      weighted+=a*weights[i*n+j];collisions[i]+=a*weights[i*n+j];collisions[j]+=a*weights[i*n+j];
    }
    return [area,weighted];
  }
  function local(i){
    let cost=0;for(let j=0;j<n;j++)if(i!==j)cost+=rectOverlap(board[i],board[j])*weights[i*n+j];return cost;
  }
  function optimizeAxis(i,axis) {
    const t=board[i],other=3-axis,w=t[axis+2],max=side-w;
    slope.fill(0,0,max+1);let value=0,rate=0;
    function delta(x,d){if(x<=0)rate+=d;else if(x<=max)slope[x]+=d;}
    for(let j=0;j<n;j++)if(i!==j){
      const b=board[j],coef=weights[i*n+j]*overlap(t[other],t[other+2],b[other],b[other+2]);
      if(!coef)continue;
      const x=b[axis],v=b[axis+2];
      value+=coef*overlap(0,w,x,v);
      delta(x-w,coef);delta(x+v-w,-coef);delta(x,-coef);delta(x+v,coef);
    }
    let valueMin=value,best=0,count=1;
    for(let x=1;x<=max;x++){
      value+=rate;rate+=slope[x];
      if(value<valueMin-1e-6){valueMin=value;best=x;count=1;}
      else if(Math.abs(value-valueMin)<1e-6&&random()<1/++count)best=x;
    }
    t[axis]=best;
    return valueMin;
  }
  let [area,cost]=measure(), best=board.map(t=>t.slice()), smallest=area, stalls=0;
  const history=[[0,area]],rounds=options.rounds??15000;
  for(let step=1;step<=rounds&&smallest;step++){
    let i=rand(n);if(random()<.85){let total=collisions.reduce((a,b)=>a+b,0),pick=random()*total;for(i=0;i<n-1&&pick>=collisions[i];i++)pick-=collisions[i];}
    const initial=board[i].slice();let min=local(i),winner=initial.slice();
    for(let move=0;move<(step%9===0?5:2);move++){
      const t=initial.slice();board[i]=t;
      if(random()<.45){[t[3],t[4]]=[t[4],t[3]];t[1]=Math.min(t[1],side-t[3]);t[2]=Math.min(t[2],side-t[4]);}
      const a=1+rand(2),b=3-a;
      if(move>=2)t[b]=rand(side-t[b+2]+1);
      optimizeAxis(i,a);optimizeAxis(i,b);optimizeAxis(i,a);
      const c=local(i);
      if(c<min-1e-5||(c<=min+1e-5&&random()<.6)){min=c;winner=t.slice();}
    }
    board[i]=winner;
    let next=measure();
    stalls = next[1]<cost-.01?0:stalls+1;
    [area,cost]=next;
    if(area<smallest){smallest=area;best=board.map(t=>t.slice());history.push([step,area]);}
    if(stalls>=10){
      let utility=-1, pair=[];
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){
        const fraction=rectOverlap(board[i],board[j])/weights[n*i+j];
        if(fraction>utility){utility=fraction;pair=[i,j];}
      }
      if(utility>0){
        const [i,j]=pair;weights[n*i+j]+=1.75;weights[n*j+i]+=1.75;
      }
      if(random()<.32){const k=pair[rand(2)],t=board[k],axis=1+rand(2),sz=t[axis+2];t[axis]=Math.max(0,Math.min(side-sz,t[axis]+rand(23)-11));}
      [area,cost]=measure();stalls=0;
    }
    if(step%2200===0){
      for(let k=0;k<n;k++)board[k]=best[k].slice();
      for(let k=0;k<weights.length;k++)weights[k]=1+.35*(weights[k]-1);
      [area,cost]=measure();
    }
  }
  return {board:best,minimumPairOverlap:smallest,history};
}
