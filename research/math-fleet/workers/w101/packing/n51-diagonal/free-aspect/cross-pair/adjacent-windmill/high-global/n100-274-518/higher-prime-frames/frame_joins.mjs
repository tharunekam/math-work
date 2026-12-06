/** Compile a rectilinear grid floorplan into equations on assigned panel
 * dimensions. A signed edge path is the known distance between grid lines.
 * The scheduling pass chooses an assignment order using only connectivity. */
function framePlan(template) {
  const {width,height,slots}=template,n=slots.length,all=(1<<n)-1;
  function path(mask,axis,start,end) {
    const links=Array.from({length:(axis?height:width)+1},()=>[]);
    for(let i=0;i<n;i++)if(mask&(1<<i)){
      const p=slots[i],a=p[axis],b=a+p[axis+2];
      links[a].push([b,i+1]);links[b].push([a,-(i+1)]);}
    const seen=new Set([start]),queue=[[start,[]]];
    for(let i=0;i<queue.length;i++){const [at,trace]=queue[i];if(at===end)return trace;
      for(const [to,e]of links[at])if(!seen.has(to)){seen.add(to);queue.push([to,trace.concat(e)]);}}
    return null;
  }
  const dp=new Map([[all,[1,-1]]]);
  function schedule(mask){
    if(dp.has(mask))return dp.get(mask);
    let best=Infinity,idx=-1;
    for(let i=0;i<n;i++)if(!(mask&(1<<i))){const a=slots[i];
      const known=Number(path(mask,0,a[0],a[0]+a[2])!==null)+Number(path(mask,1,a[1],a[1]+a[3])!==null);
      const cost=[100,4,0.18][known]*(1+schedule(mask|(1<<i))[0]);
      if(cost<best){best=cost;idx=i;}}
    dp.set(mask,[best,idx]);return dp.get(mask);
  }
  schedule(0);let mask=0;const steps=[];
  while(mask!==all){const i=dp.get(mask)[1],s=slots[i],next=mask|(1<<i),known=[],bounds=[];
    for(const axis of [0,1]){
      known.push(path(mask,axis,s[axis],s[axis]+s[axis+2]));
      const length=axis?height:width;
      for(let a=0;a<length;a++)for(let b=a+1;b<=length;b++)
        if(path(mask,axis,a,b)===null){const p=path(next,axis,a,b);
          if(p!==null)bounds.push([axis,p,b-a,length-b+a]);}
    }
    steps.push({i,known,bounds});mask=next;
  }
  const x=Array.from({length:width},(_,i)=>path(all,0,i,i+1)),y=Array.from({length:height},(_,i)=>path(all,1,i,i+1));
  if(x.concat(y).some(t=>!t))throw Error('Disconnected grid line');
  return {steps,x,y};
}
/** Exhaust all freely rotating, disjoint label-panel assignments to one
 * occurrence of the input floorplan. Supply an optional ordinal range on
 * the first assigned oriented rectangle to resume large searches. */
function frameJoins(rows, template, cap, {first=0,last=Infinity,limit=Infinity}={}) {
  const plan=framePlan(template),items=[],X=new Map(),Y=new Map(),XY=new Map();
  function add(m,k,p){if(!m.has(k))m.set(k,[]);m.get(k).push(p);}
  for(let j=0;j<rows.length;j++){const [a,b,z]=rows[j],m=BigInt('0x'+z);
    for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){
      const o={id:j,w,h,m};items.push(o);add(X,w,o);add(Y,h,o);add(XY,w+'/'+h,o);}}
  const assigned=Array(template.slots.length),values=[new Int32Array(assigned.length),new Int32Array(assigned.length)];
  const seen=new Set(rows.map(r=>r.slice(0,3).join('/'))),out=[],levels=new Array(assigned.length+1).fill(0);
  let calls=0,capped=false,ordinal=0;
  function sum(path,v){let a=0;for(const e of path)a+=e>0?v[e-1]:-v[-e-1];return a;}
  function recurse(layer,mask) {
    if(++calls>limit){capped=true;return;}levels[layer]++;
    if(layer===assigned.length){
      const xx=plan.x.map(p=>sum(p,values[0])),yy=plan.y.map(p=>sum(p,values[1]));
      const w=xx.reduce((s,v)=>s+v,0),h=yy.reduce((s,v)=>s+v,0),a=Math.min(w,h),b=Math.max(w,h),z=mask.toString(16);
      const k=[a,b,z].join('/');if(!seen.has(k)){seen.add(k);out.push([a,b,z,{xx,yy,donors:assigned.slice()}]);}return;
    }
    const {i,known,bounds}=plan.steps[layer],w=known[0]===null?null:sum(known[0],values[0]),h=known[1]===null?null:sum(known[1],values[1]);
    const c=w===null?(h===null?items:Y.get(h)):(h===null?X.get(w):XY.get(w+'/'+h));if(!c)return;
    for(const p of c){
      if(!layer){const j=ordinal++;if(j<first)continue;if(j>=last)break;}
      if(mask&p.m)continue;values[0][i]=p.w;values[1][i]=p.h;let legal=true;
      for(const [ax,q,lo,unused]of bounds){const v=sum(q,values[ax]);if(v<lo||v>cap-unused){legal=false;break;}}
      if(!legal)continue;assigned[i]=p.id;recurse(layer+1,mask|p.m);if(capped)return;
    }
  }
  recurse(0,0n);return {complete:!capped,first,last:Number.isFinite(last)?last:null,next:ordinal-(capped?1:0),calls,levels,rows:out};
}
export {framePlan,frameJoins};