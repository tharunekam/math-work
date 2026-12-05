function strictHints(initial,n,proof){
 const db=[null],index=Array.from({length:2*n+1},()=>[]),units=[],steps=[];
 function add(c){let id=db.length;db.push(c);for(const v of c)index[n+v].push(id);if(c.length===1)units.push(id);return id}
 for(const c of initial)add(c);
 function trace(c){const val=new Int8Array(n+1),reasons=new Int32Array(n+1),queue=[];function set(v,r){const p=Math.abs(v);if(val[p])return val[p]===(v>0?1:-1);val[p]=v>0?1:-1;reasons[p]=r;queue.push(v);return true}
 for(const v of c)if(!set(-v,0))throw Error('tautological candidate');
 let bad=0;for(const r of units)if(!set(db[r][0],r)){bad=r;break}
 for(let q=0;!bad&&q<queue.length;q++)for(const r of index[n-queue[q]]){let free=0;for(const v of db[r]){let t=val[Math.abs(v)]*(v>0?1:-1);if(t===1){free=Infinity;break}if(t===0){if(free){free=Infinity;break}free=v}}if(free===Infinity)continue;if(!free){bad=r;break}if(!set(free,r))throw Error('inconsistent propagation')}
 if(!bad)throw Error('failed RUP trace');
 const need=new Uint8Array(n+1);for(const v of db[bad])need[Math.abs(v)]=1;let backward=[bad];for(let k=queue.length-1;k>=0;k--){const v=queue[k],p=Math.abs(v),r=reasons[p];if(!need[p]||!r)continue;backward.push(r);for(const z of db[r])if(Math.abs(z)!==p)need[Math.abs(z)]=1}return backward.reverse()}
 for(const c of proof){const hs=trace(c);const id=add(c);steps.push({id,c,h:hs})}
 const required=new Set([steps.at(-1).id]);for(let j=steps.length-1;j>=0;j--)if(required.has(steps[j].id))for(const h of steps[j].h)if(h>initial.length)required.add(h);
 const kept=steps.filter(g=>required.has(g.id));let total=0;for(const g of kept){const st=new Map(g.c.map(v=>[Math.abs(v),v<0]));for(let j=0;j<g.h.length;j++){const rr=db[g.h[j]],un=[];for(const v of rr){const k=Math.abs(v);if(!st.has(k))un.push(v);else if(st.get(k)===(v>0))throw Error('satisfied hint')}if(j===g.h.length-1){if(un.length)throw Error('missing terminal conflict')}else {if(un.length!==1)throw Error('not unit');st.set(Math.abs(un[0]),un[0]>0)}total++}}
 return {retained:kept.length,hints:total,full:steps.length,steps:kept}
}
module.exports={strictHints};
