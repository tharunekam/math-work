export function nonslicingClosure(initial,S){
 const queue=[],seen=new Map(),stats=[];function add(w,h,m,recipe){if(w>S||h>S||w<=0||h<=0)return -1;if(w>h)[w,h]=[h,w];const key=w+'/'+h+'/'+m;if(seen.has(key))return -1;const id=queue.length;seen.set(key,id);queue.push({w,h,m,recipe});return id;}
 for(const [w,h,m,src]of initial)add(w,h,m,src);
 for(let loop=0;;loop++){const n=queue.length,orient=[],height=Array.from({length:S+1},()=>[]),width=Array.from({length:S+1},()=>[]),shape=new Map();
  for(let i=0;i<n;i++){const a=queue[i];for(const [w,h]of a.w===a.h?[[a.w,a.h]]:[[a.w,a.h],[a.h,a.w]]){const o={w,h,m:a.m,id:i};orient.push(o);height[h].push(o);width[w].push(o);const key=w+','+h;if(!shape.has(key))shape.set(key,[]);shape.get(key).push(o);}}
  let splits=0,rings=0,tests=0;for(const a of orient)for(const b of width[a.w])if(b.id<a.id&&!(a.m&b.m)&&a.h+b.h<=S){if(add(a.w,a.h+b.h,a.m|b.m,['join',a.w,a.id,b.id])>=0)splits++;}
  for(const a of orient)for(const b of orient){if(a.m&b.m||a.w+b.w>S||b.h<=a.h)continue;const mw=a.w+b.w,dh=b.h-a.h,ab=a.m|b.m;
    for(const e of height[dh]){if(e.w>=a.w||e.m&ab)continue;const abl=ab|e.m;for(const c of width[b.w+e.w]){if(c.m&abl||c.h+b.h>S)continue;const list=shape.get((a.w-e.w)+','+(c.h+dh));if(!list)continue;for(const d of list){tests++;if(d.m&(abl|c.m))continue;
       if(add(mw,b.h+c.h,abl|c.m|d.m,['windmill',a.id,b.id,c.id,d.id,e.id,a.w,a.h,b.w,b.h,c.h,e.w])>=0)rings++;}}}}
  stats.push([n,splits,rings,tests]);if(queue.length===n)break;}
 return {stats,recipes:queue.map(v=>[v.w,v.h,v.m.toString(16),v.recipe]),fullWidth:queue.filter(r=>r.h===S).map(r=>[r.w,r.m.toString(16)])};}
