/** Horizontal contacts are parent links to an earlier tile's right edge.
 * A separate bottom-to-top order places each tile at its lowest legal y.
 * Every complete axis-aligned integral rectangle tiling has this description:
 * a nonzero left edge meets an earlier right edge and a nonzero bottom edge
 * meets a lower tile. The search below samples such descriptions. */
export function contactForest(tiles, side, {seed=1,iterations=0}={}) {
  const data=tiles.slice().sort((a,b)=>a[1]-b[1]||a[2]-b[2]);
  const n=data.length, labels=data.map(t=>t[0]);
  const width=new Int32Array(n),height=new Int32Array(n);
  const left=new Int32Array(n),bottom=new Int32Array(n),order=new Int32Array(n);
  function initial() {
    const parent=Array(n).fill(-1),turn=data.map(([k,,,w])=>w-k);
    const below=data.map((_,i)=>i).sort((i,j)=>data[i][2]-data[j][2]||data[i][1]-data[j][1]);
    for(let i=0;i<n;i++){
      const [,x,y,,h]=data[i];let score=2*x;
      for(let j=0;j<i;j++){
        const [,u,v,w,t]=data[j],overlap=Math.min(y+h,v+t)-Math.max(y,v);
        const distance=2*Math.abs(x-u-w)+(overlap>0?0:1);
        if(distance<score){parent[i]=j;score=distance;}
      }
    }
    return {parent,turn,below};
  }
  function evaluate(s,save=false) {
    let xEnd=0,yEnd=0,lost=0,crossing=0;
    for(let i=0;i<n;i++) {
      const p=s.parent[i];
      width[i]=labels[i]+s.turn[i];height[i]=2*labels[i]+1-width[i];
      left[i]=p<0?0:left[p]+width[p];xEnd=Math.max(xEnd,left[i]+width[i]);
    }
    for(let q=0;q<n;q++) {
      const i=s.below[q],end=left[i]+width[i];let y=0;
      for(let k=0;k<q;k++){
        const j=s.below[k];
        if(left[j]<end && left[i]<left[j]+width[j])y=Math.max(y,bottom[j]+height[j]);
      }
      bottom[i]=y;order[i]=q;yEnd=Math.max(yEnd,y+height[i]);
      const insideW=Math.max(0,Math.min(width[i],side-left[i]));
      const insideH=Math.max(0,Math.min(height[i],side-y));
      lost+=width[i]*height[i]-insideW*insideH;
      crossing+=Math.max(0,end-side)+Math.max(0,y+height[i]-side);
    }
    const energy=lost+3*crossing+4*(Math.max(0,xEnd-side)+Math.max(0,yEnd-side));
    return {width:xEnd,height:yEnd,lost,crossing,energy,...(save?{tiles:labels.map((k,i)=>[k,left[i],bottom[i],width[i],height[i]])}:{})};
  }
  let state=seed>>>0;
  const rng=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  const integer=m=>Math.floor(rng()*m),copy=s=>({parent:s.parent.slice(),turn:s.turn.slice(),below:s.below.slice()});
  let current=initial(),value=evaluate(current),best=copy(current),score=value.energy,at=0,accepted=0;
  const start={...value};
  for(let step=1;step<=iterations&&score;step++){
    const phase=step%12000;
    if(!phase){current=copy(best);value=evaluate(current);}
    const next=copy(current),choice=integer(100);
    let i=integer(n);
    if(choice<31){next.turn[i]^=1;if(choice<4)next.turn[integer(n)]^=1;}
    else if(choice<68){
      if(!i)i=n-1;
      const options=[];
      if(i>0){
        const near=integer(7)?12:side;
        if(left[i]<=near)options.push(-1);
        for(let j=0;j<i;j++)if(Math.abs(left[j]+width[j]-left[i])<=near)options.push(j);
      }
      next.parent[i]=options.length?options[integer(options.length)]:integer(i+1)-1;
    }else{
      const a=order[i],distance=integer(8)?1+integer(5):1+integer(n);
      const b=Math.max(0,Math.min(n-1,a+(integer(2)?1:-1)*distance));
      next.below.splice(a,1);next.below.splice(b,0,i);
    }
    const trial=evaluate(next),temperature=(90+50*(Math.floor(step/12000)%5))*Math.pow(.003,phase/12000);
    if(trial.energy<=value.energy||rng()<Math.exp((value.energy-trial.energy)/temperature)){
      current=next;value=trial;accepted++;
      if(value.energy<score){best=copy(current);score=value.energy;at=step;}
    }else evaluate(current);
  }
  return {side,seed,iterations,accepted,at,start,best:evaluate(best,true),state:best};
}
