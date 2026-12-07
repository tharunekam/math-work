function windmillFrames(side,labels,seed,box,keep,visited=null){
 const [center,cx,cy,cw,ch]=box,old=new Map(seed.map(t=>[t[0],t])),F=labels.filter(k=>k!==center),index=new Map(labels.map((k,i)=>[k,i])),board=seed.filter(t=>t[0]!==center);
 const output={possibilities:0,best:Infinity,counts:[],retained:[]};
 const intersects=(a,b)=>a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4];
 const down=(t)=>[t[0],2*cx+cw-t[1]-t[3],t[2],t[3],t[4]];
 function masks(t){let l=0,r=0;const k=t[0];for(const u of board)if((u[0]===k&&t.some((v,j)=>v!==u[j]))||(u[0]!==k&&intersects(u,t))){const i=index.get(u[0]);if(i<32)l|=1<<i;else r|=1<<(i-32);}return[l,r];}
 function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
 const base=masks(box),fixed=old.get(center);if(fixed&&box.some((v,j)=>v!==fixed[j])){const i=index.get(center);if(i<32)base[0]|=1<<i;else base[1]|=1<<(i-32);}
 for(let flip=0;flip<2;flip++){const options=[[],[],[],[]];for(const k of F)for(const w of [k,k+1]){const h=2*k+1-w;const positions=[[k,cx,cy-h,w,h],[k,cx+cw,cy,w,h],[k,cx+cw-w,cy+ch,w,h],[k,cx-w,cy+ch-h,w,h]];
  for(const[j,raw]of positions.entries()){const t=flip?down(raw):raw;if(t[1]<0||t[2]<0||t[1]+w>side||t[2]+h>side)continue;const[a,b]=masks(t);options[j].push([t,a,b]);}}
 function visit(level,l,r,rows){if(level===4){const score=pop(l)+pop(r);output.possibilities++;output.best=Math.min(output.best,score);output.counts[score]=(output.counts[score]||0)+1;if(score<=keep){const v=[flip,score,box,rows.map(q=>q.slice()),labels.filter((k,i)=>i<32?(l&(1<<i)):(r&(1<<(i-32))))];if(visited)visited(v);else output.retained.push(v);}return;}
 for(const[t,a,b]of options[level]){if(rows.some(o=>o[0]===t[0]))continue;rows.push(t);visit(level+1,l|a,r|b,rows);rows.pop();}}visit(0,base[0],base[1],[]);}return output;}
export {windmillFrames};
