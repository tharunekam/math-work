function translateGoals(S,rows,missing){const goals=new Map([[3,2],[68,67],[70,71]]),options=[];
 for(const old of rows){const[k,x,y,w,h]=old;if(!goals.has(k))continue;const t=goals.get(k),positions=[];
  for(const W of[t,t+1]){const H=2*t+1-W;for(let dx=Math.min(0,w-W);dx<=Math.max(0,w-W);dx++)for(let dy=Math.min(0,h-H);dy<=Math.max(0,h-H);dy++)if(x+dx>=0&&y+dy>=0&&x+dx+W<=S&&y+dy+H<=S)positions.push([t,x+dx,y+dy,W,H]);}
  options.push(positions);}
 if(options.length!==3)throw Error("fixture missing a changed label");const intersection=(a,b)=>a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4],others=rows.filter(t=>!goals.has(t[0])),out=[];for(const a of options[0])for(const b of options[1])for(const c of options[2]){
  if(intersection(a,b)||intersection(a,c)||intersection(b,c))continue;const moved=[a,b,c],released=others.filter(o=>moved.some(t=>intersection(t,o))),retained=others.filter(o=>!moved.some(t=>intersection(t,o)));
  out.push({fixed:[...moved,...retained],changed:moved,released:released.map(t=>t[0]),missing:[missing,...released.map(t=>t[0])]});}
 return out;
}
function freeRectangles(S,obstacles){let free=[[0,0,S,S]];for(const[,x,y,w,h]of obstacles){free=removeRect(free,x,y,w,h);}return free;}
function removeRect(free,x,y,w,h){const next=[];for(const [X,Y,W,H]of free){if(x>=X+W||X>=x+w||y>=Y+H||Y>=y+h){next.push([X,Y,W,H]);continue;}if(x>X)next.push([X,Y,x-X,H]);if(x+w<X+W)next.push([x+w,Y,X+W-x-w,H]);if(y>Y)next.push([X,Y,W,y-Y]);if(y+h<Y+H)next.push([X,y+h,W,Y+H-y-h]);}return next.filter((a,i)=>!next.some((b,j)=>i!==j&&b[0]<=a[0]&&b[1]<=a[1]&&a[0]+a[2]<=b[0]+b[2]&&a[1]+a[3]<=b[1]+b[3]&&(a.join()!==b.join()||i>j)));}
function attempt(S,initial,remaining,cap=3000){const z={answer:null,nodes:0};function f(room,ks,arr){if(!ks.length){z.answer=[...initial,...arr];return true;}if(z.nodes++>=cap)return true;let best=null,idx=-1;for(const [i,k]of ks.entries()){let moves=[],seen=new Set();for(const[x,y,w,h]of room)for(const W of[k,k+1]){const H=2*k+1-W;if(W>w||H>h)continue;for(const u of[x,x+w-W])for(const v of[y,y+h-H]){const key=u+','+v+','+W;if(!seen.has(key)){seen.add(key);moves.push([k,u,v,W,H]);}}}if(!moves.length)return false;if(!best||moves.length<best.length){best=moves;idx=i;}}const rest=ks.filter((_,j)=>j!==idx);for(const t of best)if(f(removeRect(room,...t.slice(1)),rest,[...arr,t]))return true;return false;}f(freeRectangles(S,initial),remaining,[]);return z;}
export {translateGoals,attempt};
