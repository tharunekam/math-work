/** Improve a rectangle sequence pair by changing critical-path adjacencies. */
function criticalGeometry(boxes,state,side) {
  const n=boxes.length,rank=new Int16Array(n),x=new Int32Array(n),y=new Int32Array(n),
    right=new Int32Array(n),top=new Int32Array(n),w=new Int16Array(n),h=new Int16Array(n);
  for(let i=0;i<n;i++){rank[state.minus[i]]=i;const b=boxes[i];w[i]=b[state.turn[i]];h[i]=b[1-state.turn[i]];}
  let width=0,height=0;
  for(let i=0;i<n;i++){
    const k=state.plus[i];for(let j=0;j<i;j++){const a=state.plus[j];
      if(rank[a]<rank[k])x[k]=Math.max(x[k],x[a]+w[a]);else y[k]=Math.max(y[k],y[a]+h[a]);}
    width=Math.max(width,x[k]+w[k]);height=Math.max(height,y[k]+h[k]);
  }
  const critical=[];let pressure=0;
  for(let i=n-1;i>=0;i--){
    const k=state.plus[i];right[k]=w[k];top[k]=h[k];
    for(let j=i+1;j<n;j++){const a=state.plus[j];
      if(rank[k]<rank[a])right[k]=Math.max(right[k],w[k]+right[a]);
      else top[k]=Math.max(top[k],h[k]+top[a]);}
    const wide=x[k]+right[k],high=y[k]+top[k];
    pressure+=Math.max(0,wide-side+1)**2+Math.max(0,high-side+1)**2;
    if(wide>=width-1&&width>=side-2)critical.push([k,0]);
    if(high>=height-1&&height>=side-2)critical.push([k,1]);
  }
  const a=Math.max(0,width-side),b=Math.max(0,height-side);
  const energy=a+b+.25*Math.max(a,b)+.12*(width*height-side*side)/side+.005*pressure/n;
  return {width,height,energy,critical,rank,x,y,w,h};
}

function criticalSearch(boxes,initial,side,seed,iterations){
  let r=seed>>>0;function random(){r^=r<<13;r^=r>>>17;r^=r<<5;return (r>>>0)/4294967296;}
  function copy(s){return {plus:s.plus.slice(),minus:s.minus.slice(),turn:s.turn.slice()};}
  let current=copy(initial),cv=criticalGeometry(boxes,current,side),best=copy(initial),bv=cv;
  const n=boxes.length,history=[];let bestAt=0;
  for(let it=1;it<=iterations && (bv.width>side||bv.height>side);it++){
    const phase=(it-1)%20000;if(phase===0){current=copy(best);cv=bv;}
    const s=copy(current),op=random();
    if(op<.57&&cv.critical.length){
      const [a,axis]=cv.critical[Math.floor(random()*cv.critical.length)],arank=s.plus.indexOf(a);
      const contacts=[];
      for(let j=0;j<arank;j++){const b=s.plus[j];
        if(axis===0&&cv.rank[b]<cv.rank[a]&&cv.x[b]+cv.w[b]===cv.x[a])contacts.push(b);
        if(axis===1&&cv.rank[b]>cv.rank[a]&&cv.y[b]+cv.h[b]===cv.y[a])contacts.push(b);}
      if(!contacts.length||random()<.15)s.turn[a]^=1;
      else {
        const b=contacts[Math.floor(random()*contacts.length)],order=random()<.5?s.plus:s.minus;
        const pi=order.indexOf(a),pj=order.indexOf(b);
        if(random()<.35)[order[pi],order[pj]]=[order[pj],order[pi]];
        else if(random()<.5){order.splice(pi,1);order.splice(order.indexOf(b)+(pi<pj?1:0),0,a);}
        else{order.splice(pj,1);order.splice(order.indexOf(a)+(pi>pj?1:0),0,b);}
      }
    }else if(op<.65){s.turn[Math.floor(random()*n)]^=1;}
    else{
      const order=random()<.5?s.plus:s.minus,i=Math.floor(random()*n);
      const distance=1+Math.floor(random()**3*(n-1)),j=Math.max(0,Math.min(n-1,i+(random()<.5?-distance:distance)));
      if(random()<.6)[order[i],order[j]]=[order[j],order[i]];else order.splice(j,0,order.splice(i,1)[0]);
    }
    const next=criticalGeometry(boxes,s,side),temp=(1.7+Math.floor(it/20000)%5)*Math.pow(.008,phase/20000);
    if(next.energy<=cv.energy||random()<Math.exp((cv.energy-next.energy)/temp)){current=s;cv=next;}
    if(next.energy<bv.energy){best=s;bv=next;bestAt=it;}
  }
  return {width:bv.width,height:bv.height,energy:bv.energy,bestAt,seed,iterations,state:best,
    poses:boxes.map((_,i)=>[i,bv.x[i],bv.y[i],bv.w[i],bv.h[i]])};
}
export {criticalGeometry,criticalSearch};
