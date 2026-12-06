/** All seven-panel rectangular frame joins on the two simple 4x4-grid
 * patterns, using any positive integer spacing for grid lines. Each
 * input rectangle may rotate. Dimensions are deduplicated up to a turn. */
function sevenPanelJoins(rows,cap) {
 const all=[],X=new Map(),Y=new Map(),XY=new Map(),seen=new Set(rows.map(r=>r.slice(0,3).join('/'))),out=[];
 function put(map,k,v){if(!map.has(k))map.set(k,[]);map.get(k).push(v);}
 for(let id=0;id<rows.length;id++){const [u,v,z]=rows[id],m=BigInt('0x'+z);
  for(const [w,h]of u===v?[[u,v]]:[[u,v],[v,u]]){const p={w,h,m,id};all.push(p);put(X,w,p);put(Y,h,p);put(XY,w+'/'+h,p);}}
 const stats=[{seeds:0,complete:0},{seeds:0,complete:0}];
 function record(type,xx,yy,pieces,mask){
  stats[type].complete++;const w=xx.reduce((a,b)=>a+b),h=yy.reduce((a,b)=>a+b);
  const u=Math.min(w,h),v=Math.max(w,h),z=mask.toString(16),key=[u,v,z].join('/');
  if(seen.has(key))return;seen.add(key);out.push([u,v,z,{type,xx,yy,donors:pieces.map(p=>p.id)}]);
 }
 for(const center of all)for(const bottom of all){
  const b=center.w,f=center.h,a=bottom.w-b,e=bottom.h;
  if(a<1||e+f>=cap||(center.m&bottom.m))continue;
  const seed=center.m|bottom.m;stats[0].seeds++;stats[1].seeds++;
  // Grid pattern A,B,C,D,E,F,G. E is the 1x1 central grid cell.
  for(const B of Y.get(e+f)||[]){const c=B.w;if(a+b+c>=cap||B.m&seed)continue;const m1=seed|B.m;
   for(const F of X.get(b+c)||[]){const g=F.h;if(e+f+g>=cap||F.m&m1)continue;const m2=m1|F.m;
    for(const C of Y.get(e+f+g)||[]){const d=C.w;if(a+b+c+d>cap||C.m&m2)continue;const m3=m2|C.m;
     for(const G of X.get(b+c+d)||[]){const h=G.h;if(e+f+g+h>cap||G.m&m3)continue;const m4=m3|G.m;
      for(const D of XY.get(a+'/'+(f+g+h))||[])if(!(D.m&m4))
       record(0,[a,b,c,d],[e,f,g,h],[bottom,B,C,D,center,F,G],m4|D.m);}}}}
  // In the second pattern D is central, with C touching its left edge.
  for(const C of X.get(a)||[]){const g=C.h-f;if(g<1||e+f+g>=cap||C.m&seed)continue;const m1=seed|C.m;
   for(const E of Y.get(g)||[]){const c=E.w-b;if(c<1||a+b+c>=cap||E.m&m1)continue;const m2=m1|E.m;
    for(const B of Y.get(e+f)||[]){const d=B.w-c;if(d<1||a+b+c+d>cap||B.m&m2)continue;const m3=m2|B.m;
     for(const F of X.get(d)||[]){const h=F.h-g;if(h<1||e+f+g+h>cap||F.m&m3)continue;const m4=m3|F.m;
      for(const G of XY.get((a+b+c)+'/'+h)||[])if(!(G.m&m4))
       record(1,[a,b,c,d],[e,f,g,h],[bottom,B,C,center,E,F,G],m4|G.m);}}}}
 }
 return {stats,rows:out};
}
export {sevenPanelJoins};