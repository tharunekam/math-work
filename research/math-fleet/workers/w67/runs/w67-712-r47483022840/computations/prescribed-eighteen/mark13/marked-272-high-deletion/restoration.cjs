'use strict';
function system(n,word) {
  const points=[], pairs=[], index=new Int16Array(1<<n), bits=new Uint8Array(1<<n);
  const degree=new Int16Array(n),codeg=Array.from({length:n},()=>new Int16Array(n));
  let pos=0;
  for (let a=0;a<n;a++) for(let b=a+1;b<n;b++){
    index[1<<a|1<<b]=pairs.length; pairs.push([a,b]);
    for(let c=b+1;c<n;c++) if(word[pos++]==='1'){
      points.push([a,b,c]);bits[1<<a|1<<b|1<<c]=1;
      for(const i of [a,b,c])degree[i]++;
      for(const [i,j] of [[a,b],[a,c],[b,c]])codeg[i][j]=++codeg[j][i];
    }
  }
  if(pos!==word.length)throw Error('input length');
  const faces=points.map(([a,b,c])=>[index[1<<a|1<<b],index[1<<a|1<<c],index[1<<b|1<<c]]);
  return{n,word,points,pairs,index,bits,degree,codeg,faces};
}
function complete(g,initial,required,floor,binary){
  const st=initial.slice(),deg=new Int16Array(g.n),out=[];
  let nodes=0,available=0;
  if(!binary) for(let k=0;k<st.length;k++){
    const [u,v]=g.pairs[k]; if(g.codeg[u][v]>=11){if(st[k]>0)return {nodes,out};st[k]=-1;}
  }
  for(const f of g.faces) if(f.every(k=>st[k]>=0)){
    const unknown=f.filter(k=>st[k]===0);
    if(!unknown.length)return {nodes,out};
    if(unknown.length===1)st[unknown[0]]=-1;
  }
  for(let k=0;k<st.length;k++) if(st[k]>=0){const[u,v]=g.pairs[k];deg[u]++;deg[v]++;available++;}
  const active=g.faces.filter(f=>f.every(k=>st[k]>=0));
  function drop(k,remain){const[u,v]=g.pairs[k];st[k]=-1;deg[u]--;deg[v]--;dfs(remain);deg[u]++;deg[v]++;st[k]=0;}
  function dfs(left){
    nodes++;if(left<0||deg.some((d,i)=>d<floor[i]))return;
    let best=null,forced=-1,packing=0;const used=new Uint8Array(st.length),hits=new Uint16Array(st.length);
    for(const tri of active){
      if(tri.some(k=>st[k]<0))continue;
      const live=tri.filter(k=>{const[u,v]=g.pairs[k];return st[k]===0&&deg[u]>floor[u]&&deg[v]>floor[v];});
      if(!live.length)return;
      if(best===null||live.length<best.length)best=live;
      if(live.length===1)forced=live[0];
      for(const k of live)hits[k]++;
      if(live.every(k=>!used[k])){if(++packing>left)return;for(const k of live)used[k]=1;}
    }
    if(best===null){if(left)throw Error('strict improvement of finite maximal pair bound');if(deg.some(x=>x>11))return;out.push(Array.from(st,x=>x<0?'0':'1').join(''));return;}
    if(binary){let p=forced;if(p<0){p=0;for(let k=1;k<hits.length;k++)if(hits[k]>hits[p])p=k;}
      drop(p,left-1);if(forced<0){st[p]=1;dfs(left);st[p]=0;}return;
    }
    best.sort((a,b)=>hits[b]-hits[a]);
    for(const k of best){drop(k,left-1);st[k]=1;}for(const k of best)st[k]=0;
  }
  dfs(available-required);out.sort();return{nodes,out};
}
function grow(old,link,n){
  const g=system(n,old),out=[];let p=0;
  for(let a=0;a<=n;a++)for(let b=a+1;b<=n;b++)for(let c=b+1;c<=n;c++)
    out.push(c===n?link[g.index[1<<a|1<<b]]:old[p++]);
  return out.join('');
}
function rootLayer(words,start=0,end=words.length){
  const rows=[],counts={parents:end-start,flags:0,firstNodes:0,secondNodes:0,positive:0};
  for(let i=start;i<end;i++){
    const g=system(14,words[i]);
    for(let a=0;a<14;a++)for(let u=0;u<14;u++)if(u!==a)for(let v=0;v<u;v++)if(v!==a){
      const initial=new Int8Array(91),floor=Array.from(g.degree,(d,w)=>(w===a?52:w===u||w===v?55:53)-d);
      for(let w=0;w<14;w++)if(w!==a)initial[g.index[1<<a|1<<w]]=w===u||w===v?-1:1;
      const need=272-g.points.length,p=complete(g,initial,need,floor,false),q=complete(g,initial,need,Array(14).fill(0),true);
      if(p.out.join(',')!==q.out.join(','))throw Error('disagreement in first restoration '+[i,a,u,v]);
      counts.flags++;counts.firstNodes+=p.nodes;counts.secondNodes+=q.nodes;counts.positive+=p.out.length;
      if(p.out.length)rows.push([i,a,u,v,p.out]);
    }
  }
  return{counts,rows};
}
function twinGroups(g,candidates){
  const groups=[];for(const u of candidates){
    const isTwin=v=>g.pairs.every(([a,b])=>a===u||b===u||a===v||b===v||
      g.bits[1<<a|1<<b|1<<u]===g.bits[1<<a|1<<b|1<<v]);
    const cl=groups.find(c=>isTwin(c[0]));if(cl)cl.push(u);else groups.push([u]);
  }return groups;
}
function outsideLayer(word,a,b){
  const g=system(15,word),Q=Array.from({length:15},(_,i)=>i).filter(i=>i!==a&&i!==b);
  const groups=twinGroups(g,Q),order=groups.flat(),type=new Int8Array(15),records=[];
  const same=order.map((v,k)=>groups.some(q=>q.includes(v)&&q.includes(order[k+1])));
  const floor=Array.from(g.degree,(d,i)=>(i===a||i===b?59:g.bits[1<<a|1<<b|1<<i]?60:62)-d);
  const counts={patterns:0,rootPass:0,firstNodes:0,secondNodes:0,positive:0};
  function evalPattern(){
    counts.patterns++;let na=0,nb=0;for(const q of Q){na+=type[q]&1;nb+=type[q]>>1;}
    if(na<floor[a]||nb<floor[b]||na>11||nb>11)return;counts.rootPass++;
    const init=new Int8Array(g.pairs.length);init[g.index[1<<a|1<<b]]=-1;
    for(const u of Q){init[g.index[1<<a|1<<u]]=type[u]&1?1:-1;init[g.index[1<<b|1<<u]]=type[u]&2?1:-1;}
    const p=complete(g,init,62,floor,false),q=complete(g,init,62,floor,true);
    if(p.out.join(',')!==q.out.join(','))throw Error('disagreement in outside restoration');
    counts.firstNodes+=p.nodes;counts.secondNodes+=q.nodes;counts.positive+=p.out.length;records.push(...p.out);
  }
  function recurse(k,min){if(k===order.length){evalPattern();return;}for(let z=min;z<=3;z++){type[order[k]]=z;recurse(k+1,same[k]?z:0);}}
  recurse(0,0);return{groups,counts,records};
}
module.exports={system,complete,grow,rootLayer,outsideLayer,twinGroups};
