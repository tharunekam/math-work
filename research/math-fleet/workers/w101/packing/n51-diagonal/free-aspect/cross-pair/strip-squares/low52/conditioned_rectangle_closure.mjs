// Close rooted, orientation-free integer rectangles under edge joins and the
// five-block cyclic windmill. Every node keeps its construction and exact origin.
export function rectangleClosure(available,side,maskHex,ceiling=100000) {
  const mask=BigInt("0x"+maskHex),states=[],seen=new Map(),edges=new Map(),rounds=[];
  let cursor=0,joins=0,windPairs=0,windShape=0;
  function add(w,h,m,kind,parts) {
    if(w>side||h>side||w<1||h<1||(m&~mask))return;
    const a=Math.min(w,h),b=Math.max(w,h),key=a+","+b+","+m.toString(16);
    if(seen.has(key))return;
    seen.set(key,states.length);states.push({w:a,h:b,m,turned:w>h,kind,parts});
  }
  for(const [w,h,m,source] of available)add(w,h,BigInt("0x"+m),"source",source);
  function goal() {return seen.get(side+","+side+","+maskHex)}
  function finish(status){
    const done=goal(),used=new Map();
    function trace(i) {
      if(used.has(i))return;const p=states[i];
      used.set(i,{...p,m:p.m.toString(16)});
      if(p.kind==="edge")for(const id of p.parts.slice(0,2))trace(id);
      if(p.kind==="windmill")for(const id of p.parts.ids)trace(id);
    }
    if(done!==undefined)trace(done);
    return {status,states:states.length,joins,windPairs,windShape,rounds,root:done,construction:[...used.entries()]};
  }
  for(;;){
    while(cursor<states.length){
      if(goal()!==undefined)return finish("found");
      if(states.length>ceiling)return finish("limited");
      const i=cursor++,p=states[i];
      for(const [w,h] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
        if(!edges.has(w))edges.set(w,[]);const support=edges.get(w);
        for(const [j,depth] of support){
          joins++;const q=states[j];if(h+depth<=side&&!(q.m&p.m))
            add(w,h+depth,p.m|q.m,"edge",[i,j,w,h]);
        }
        support.push([i,h]);
      }
    }
    const byW=new Map(),byH=new Map(),byShape=new Map(),key=(w,h)=>w*(side+1)+h;
    function append(t,k,z){if(!t.has(k))t.set(k,[]);t.get(k).push(z)}
    for(const [i,p]of states.entries())for(const [w,h]of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
      const item={i,w,h,m:p.m};append(byW,w,item);append(byH,h,item);append(byShape,key(w,h),item);
    }
    const before=states.length;
    for(const units of byShape.values())for(const c of units)for(const [a,lefts]of byW){
      if(a+c.w>=side)continue;
      const tops=byW.get(a+c.w);if(!tops)continue;
      for(const l of lefts){
        const b=l.h-c.h;if(b<=0||l.m&c.m)continue;
        for(const t of tops){
          const H=t.h+l.h;if(H>side||(l.m|c.m)&t.m)continue;
          const rights=byH.get(t.h+c.h);if(!rights)continue;
          for(const r of rights){const W=a+c.w+r.w;
            if(W>side||(c.m|l.m|t.m)&r.m)continue;
            const base=byShape.get(key(c.w+r.w,b));if(!base)continue;windShape++;
            const used=c.m|l.m|t.m|r.m;
            for(const d of base){windPairs++;if(used&d.m)continue;
              add(W,H,used|d.m,"windmill",{ids:[l.i,d.i,r.i,t.i,c.i],boxes:[[0,0,l.w,l.h],[a,0,d.w,d.h],[a+c.w,b,r.w,r.h],[0,b+c.h,t.w,t.h],[a,b,c.w,c.h]]});
              if(goal()!==undefined)return finish("found");
            }
          }
        }
      }
    }
    rounds.push({initial:before,windmill_additions:states.length-before});
    if(before===states.length)return finish("closed");
    if(states.length>ceiling)return finish("limited");
  }
}
