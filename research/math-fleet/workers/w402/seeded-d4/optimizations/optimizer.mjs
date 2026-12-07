export function optimizeSeed(root,barred,initialRows,initialTape,options){
 const params={limit:60000,rounds:20000,depth:12,seconds:25,...options},start=Date.now(), stopAt=start+params.seconds*1000;
 const memo=new Map(), sources=new Map(), stats={states:0,branches:0,scans:0,walks:0,tries:0,improved:0,exhausted:0};
 function pop(v){v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;}
 const cacheKey=g=>g.join(',');
 const data=key=>memo.get(key);
 function state(g){const key=cacheKey(g);if(memo.has(key))return data(key);const deg=g.map(pop),high=deg.reduce((m,v,i)=>m|(v>=4?1<<i:0),0),closed=barred.every(([u,v])=>g[u]&(1<<v))?23:g.some((row,i)=>deg[i]>=4&&(row&high))?22:null;
  const eligible=deg.flatMap((d,i)=>d<(i<2?2:3)?[i]:[]),ready=eligible.filter(i=>i<2||deg[0]>=2&&deg[1]>=2);
  let initial=0;for(let i=2;i<g.length;i++)if(!(deg[i]>=3&&(g[i]&(3|high))))initial|=1<<i;
  if(closed===null&&!ready.length)throw Error('unexplained terminal');
  const obj={key,g,deg,high,closed,eligible,ready,initial,ways:new Map(),best:closed===null?Infinity:1,pivot:closed,lower:1};memo.set(key,obj);stats.states++;return obj;
 }
 function grow(g,u,v){const a=g.slice();if(v===g.length)a.push(0);a[u]|=1<<v;a[v]|=1<<u;return a;}
 function prune(g,u,targets,past=null){stats.scans++;function walk(v,used,k){stats.walks++;let row=g[v]&~used;if(v===u&&past!==null)row&=past;if(k===1){targets&=~row;return;}while(row&&targets){const bit=1<<(31-Math.clz32(row));row^=bit;const next=31-Math.clz32(bit);walk(next,used|bit,k-1);}}
  for(const k of [3,7,15])if(targets)walk(u,1<<u,k);return targets;
 }
 function children(st,u){if(st.ways.has(u))return st.ways.get(u);
  const g=st.g,allowed=prune(g,u,st.initial&~g[u]&~(1<<u)),groups=[],seen=new Map();
  for(let w=2;w<g.length;w++)if(allowed&(1<<w)){if(!seen.has(g[w])){const row=[];groups.push(row);seen.set(g[w],row);}seen.get(g[w]).push(w);}
  const cs=[];function choose(i,old,left){if(i<groups.length){const group=groups[i];for(let k=0;k<=Math.min(left,group.length);k++)choose(i+1,old.concat(group.slice(0,k)),left-k);return;}
   if(g.length+left>21)return;let next=g,past=0;for(const v of old){if(past&&!prune(next,u,1<<v,past))return;next=grow(next,u,v);past|=1<<v;}
   for(let k=0;k<left;k++)next=grow(next,u,next.length);cs.push(state(next));}
  choose(0,[],(u<2?2:3)-st.deg[u]);st.ways.set(u,cs);stats.branches++;return cs;
 }
 const ends=Array(initialRows.length),stack=[];for(let i=0;i<initialRows.length;i++){while(stack.length&&initialRows[stack.at(-1)].depth>=initialRows[i].depth)ends[stack.pop()]=i;stack.push(i);}
 while(stack.length)ends[stack.pop()]=initialRows.length;
 for(let i=initialRows.length-1;i>=0;i--){const st=state(initialRows[i].g),size=ends[i]-i;if(size<st.best){st.best=size;st.pivot=initialTape[i];}if(st.best===1)st.lower=1;}
 for(let i=0;i<initialRows.length;i++){const st=state(initialRows[i].g);if(st.closed!==null)continue;const cs=children(st,initialTape[i]);let j=i+1;for(const c of cs){if(c.key!==cacheKey(initialRows[j].g))throw Error('initial physical child list mismatch');j=ends[j];}if(j!==ends[i])throw Error('original coverage differs');}
 const initial=state(root);if(initial.best!==initialRows.length)throw Error('wrong original root');
 function publish(st,u,cs){const score=1+cs.reduce((n,c)=>n+c.best,0);if(score<st.best){st.best=score;st.pivot=u;stats.improved++;}return score;}
 function order(st){return st.ready.map(u=>{const cs=children(st,u);publish(st,u,cs);return {u,cs,lo:1+cs.reduce((n,c)=>n+c.lower,0),unknown:cs.filter(c=>c.best===Infinity).length};})
  .sort((a,b)=>a.lo-b.lo||a.unknown-b.unknown||a.u-b.u);}
 function limited(st,cap,depth){if(st.best===1||st.lower>=Math.min(cap,st.best))return;
  if(depth===0||stats.tries>=params.rounds||memo.size>params.limit||Date.now()>stopAt){stats.exhausted++;return;}
  stats.tries++;const branches=order(st);for(const b of branches){let limit=Math.min(cap,st.best);
    if(b.lo>=limit)continue;
    const cs=b.cs.slice().sort((a,b)=>Number(b.best===Infinity)-Number(a.best===Infinity)||b.lower-a.lower);
    for(const c of cs){
     limit=Math.min(cap,st.best);const other=b.cs.reduce((n,k)=>n+(k===c?0:k.lower),1);
     if(c.lower<limit-other)limited(c,limit-other,depth-1);
     if(1+b.cs.reduce((n,k)=>n+k.lower,0)>=limit)break;
    }
    publish(st,b.u,b.cs);
  }
  st.lower=Math.max(st.lower,Math.min(...branches.map(b=>1+b.cs.reduce((n,c)=>n+c.lower,0))));
  if(st.lower>st.best)throw Error('lower bound exceeds verified proposal');
 }
 const progression=[];
 for(const d of [1,2,3,4,5,6,7,8]){
  for(let k=initialRows.length-1;k>=0;k--){
   const st=state(initialRows[k].g);if(st.closed!==null)continue;
   const orig=initialTape[k];publish(st,orig,children(st,orig));
   if(st.best>1&&st.best<=params.subtree&&stats.tries<params.rounds&&memo.size<=params.limit&&Date.now()<=stopAt)limited(st,st.best,Math.min(d,params.depth));
  }
  progression.push([d,initial.best,initial.lower,memo.size,stats.tries]);
  if(stats.tries>=params.rounds||memo.size>params.limit||Date.now()>stopAt)break;
 }
 const tape=[],boards=[];function emit(st,depth){const at=tape.length;boards.push({g:st.g,depth});tape.push(st.pivot);if(st.pivot===22||st.pivot===23)return;const cs=children(st,st.pivot);for(const c of cs)emit(c,depth+1);}
 emit(initial,1);return {tape,boards,report:{bounds:[initial.lower,initial.best],nodes:tape.length,maximumDepth:boards.reduce((n,x)=>Math.max(n,x.depth),0),stats,progression,elapsed:(Date.now()-start)/1000}};
}
