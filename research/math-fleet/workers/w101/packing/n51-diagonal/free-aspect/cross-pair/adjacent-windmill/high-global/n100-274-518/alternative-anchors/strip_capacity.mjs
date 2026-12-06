/** Necessary occupancy of the two strips beside a specified panel.
 * Every horizontal line through a w x h panel sees other widths summing
 * to side-w. The two gaps may be treated jointly at any panel position. */
function stripCapacity(side,w,h,others) {
  const gap=side-w;if(!gap)return {possible:true};
  const active=others.map(([a,b])=>a===b?[[a,b]]:[[a,b],[b,a]])
    .map(r=>r.filter(([x])=>x<=gap)).filter(r=>r.length);
  const bound=(1n<<BigInt(gap+1))-1n,goal=1n<<BigInt(gap),n=active.length;
  const pre=[1n],post=Array(n+1);post[n]=goal;
  for(let i=0;i<n;i++){let a=pre[i];for(const [x]of active[i])a|=pre[i]<<BigInt(x);pre.push(a&bound);}
  if(!(pre[n]&goal))return {possible:false,reason:'width-subset',gap,span:h};
  for(let i=n-1;i>=0;i--){let a=post[i+1];for(const [x]of active[i])a|=post[i+1]>>BigInt(x);post[i]=a;}
  let capacity=0;const viable=[];
  for(let i=0;i<n;i++){
    const choices=active[i].filter(([x])=>Boolean(pre[i]&(post[i+1]>>BigInt(x))));
    if(!choices.length)continue;
    let bestArea=0,bestHeight=0;
    for(const [x,y]of choices){bestArea=Math.max(bestArea,x*Math.min(h,y));bestHeight=Math.max(bestHeight,y);}
    capacity+=bestArea;viable.push(choices);
    if(!(pre[i]&post[i+1])&&bestHeight<h)
      return {possible:false,reason:'mandatory-panel-too-short',gap,span:h,height:bestHeight};
  }
  if(capacity<gap*h)return {possible:false,reason:'strip-area',gap,span:h,capacity};
  return {possible:true};
}
function allPanelStrips(side,rectangles) {
  for(let i=0;i<rectangles.length;i++){
    const [a,b]=rectangles[i],rest=rectangles.filter((_,j)=>i!==j);
    for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){
      const v=stripCapacity(side,w,h,rest);
      if(!v.possible)return {possible:false,panel:i,...v};
    }
  }
  return {possible:true};
}
export {stripCapacity,allPanelStrips};