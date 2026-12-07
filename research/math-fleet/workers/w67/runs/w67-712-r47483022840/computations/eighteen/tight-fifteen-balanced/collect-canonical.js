
function model(n,word){
 const N=1<<n,F=N-1,pop=new Uint8Array(N);for(let i=1;i<N;i++)pop[i]=1+pop[i&(i-1)];
 const G=Array.from({length:n},(_,i)=>new Int32Array(n).map((_,j)=>F&~((1<<i)|(1<<j))));
 const T=[],degree=Array(n).fill(0);let idx=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[idx++]==='1'){
  const t=(1<<i)|(1<<j)|(1<<k);T.push(t);degree[i]++;degree[j]++;degree[k]++;G[i][j]&=~(1<<k);G[i][k]&=~(1<<j);G[j][i]&=~(1<<k);G[j][k]&=~(1<<i);G[k][i]&=~(1<<j);G[k][j]&=~(1<<i);
 }
 if(idx!==word.length)throw Error('word length');const options=G.map((g,i)=>{
  const o=[];function rec(mask,can){o.push(mask);for(let m=can;m;m&=m-1){const b=m&-m,v=31-Math.clz32(b);rec(mask|b,(m^b)&g[v]);}}
  rec(0,F^(1<<i));o.sort((x,y)=>pop[y]-pop[x]);return o;
 });
 const C=Array.from({length:n+1},(_,k)=>k*(k-1)/2);
 return {n,N,F,pop,G,T,degree,options,C};
}
function split(M,minimumH,maximumH,emit){
 const {n,N,F,pop,options,C,T}=M,lo=n*(n-1)*(n-2)/6-T.length-maximumH,hi=n*(n-1)*(n-2)/6-T.length-minimumH;
 const allow=options.map((_,i)=>F^(1<<i)),need=Array(n).fill(0),R=Array(n).fill(0),cache=options.map(()=>new Map);
 const lookup=(i,a,b)=>{const key=a+b*N;let m=cache[i].get(key);if(m!==undefined)return m;
   for(const v of options[i])if(!(v&~a)&&(v&b)===b){cache[i].set(key,v);return v;}cache[i].set(key,-1);return -1;};
 let nodes=0,count=0;function go(rem,sum){
   nodes++;if(sum>hi)return;if(!rem){if(sum>=lo){emit(R,n*(n-1)*(n-2)/6-T.length-sum);count++;}return;}
   let cap=sum;const best=new Int16Array(n);for(let z=rem;z;z&=z-1){let i=31-Math.clz32(z&-z);best[i]=lookup(i,allow[i],need[i]);if(best[i]<0)return;cap+=C[pop[best[i]]];}
   if(cap<lo)return;let score=-1,u=-1,v=-1,used=0,loss=0;
   for(let m=rem;m;m&=m-1){let i=31-Math.clz32(m&-m);for(let z=best[i]&rem&~((2<<i)-1);z;z&=z-1){
    const bit=z&-z,j=31-Math.clz32(bit);if(!(best[j]>>i&1))continue;
    const ii=lookup(i,allow[i]^bit,need[i]),jj=lookup(j,allow[j]^(1<<i),need[j]);const di=ii<0?100:C[pop[best[i]]]-C[pop[ii]],dj=jj<0?100:C[pop[best[j]]]-C[pop[jj]];
    const value=1000*Math.min(di,dj)+di+dj,p=bit|(1<<i);if(!(used&p)&&di&&dj){used|=p;loss+=Math.min(di,dj);if(cap-loss<lo)return;}
    if(value>score){score=value;u=i;v=j;}
   }}
   if(u>=0){
     const vBit=1<<v,uBit=1<<u;
     if(!(need[u]&vBit)){allow[u]^=vBit;go(rem,sum);allow[u]^=vBit;}
     if(!(need[v]&uBit)){const old=need[u];need[u]|=vBit;allow[v]^=uBit;go(rem,sum);allow[v]^=uBit;need[u]=old;}
     return;
   }
   let shortest=1e6,selected=-1,choices;
   for(let z=rem;z;z&=z-1){let i=31-Math.clz32(z&-z), lower=lo-cap+C[pop[best[i]]],ans=[];
    for(const x of options[i]){const f=C[pop[x]];if(f<lower)break;if(sum+f<=hi&&!(x&~allow[i])&&(x&need[i])===need[i]){ans.push(x);if(ans.length>=shortest)break;}}
    if(!ans.length)return;if(ans.length<shortest){shortest=ans.length;selected=i;choices=ans;}
   }
   const bit=1<<selected,remaining=rem^bit;
   for(const r of choices){let changed=0,bad=false;for(let z=r&remaining;z;z&=z-1){let b=z&-z,i=31-Math.clz32(b);if(need[i]&bit){bad=true;break;}if(allow[i]&bit){allow[i]^=bit;changed|=b;}}
    if(!bad){R[selected]=r;go(remaining,sum+C[pop[r]]);}for(let z=changed;z;z&=z-1)allow[31-Math.clz32(z&-z)]|=bit;
   }
 }
 go(F,0);return {nodes,count};
}
function prepareLift(M){
 const n=M.n,T=M.T,N=1<<n,blocks=Math.ceil(T.length/32),badO=new Int32Array(N*blocks);
 const made=new Uint8Array(N);
 function init(o){if(made[o])return;made[o]=1;const off=o*blocks;for(let k=0;k<T.length;k++)if(M.pop[o&T[k]]<2)badO[off+(k>>5)]|=1<<(k&31);}
 return {...M,blocks,badO,init};
}
function lift(M,R,H,stats,record,targetE=171,targetH=11,minSigned=36){
 const {n,N,F,pop,T,degree,C,blocks,badO}=M,E=T.length,newH=targetH-H,uncost=C[n]-(targetE-E)-newH;
 if(targetE-E-newH<minSigned)return;
 if(newH<0||newH>6)throw Error('new hole budget');
 const has=new Uint8Array(N);T.forEach(t=>has[t]=1);const oldH=[],hDegree=new Int8Array(n),D=R.map(z=>pop[z]),oldA=D.reduce((a,b)=>a+b,0);
 for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
  const t=1<<a|1<<b|1<<c;if(has[t]||[a,b,c].some(v=>(R[v]&(t^(1<<v)))===(t^(1<<v))))continue;
  oldH.push(t);hDegree[a]++;hDegree[b]++;hDegree[c]++;
 }if(oldH.length!==H)throw Error('wrong parent holes');
 const requirements=[[1,1,minSigned],...(M.requirements||[])];
 if(requirements.some(([a,b,v])=>a*(targetE-E)-b*newH<v))return;
 const budgets=requirements.map(([a,b,v])=>degree.map((d,i)=>a*(d+n-1)-b*hDegree[i]-v));
 const cap=degree.map((_,i)=>Math.min(...requirements.map(([a],j)=>Math.floor(budgets[j][i]/a))));
 const incomingBad=Array.from({length:n},()=>new Int32Array(blocks));
 for(let i=0;i<n;i++)for(let j=0;j<T.length;j++)if(!(T[j]>>i&1)||!(R[i]&T[j]))incomingBad[i][j>>5]|=1<<(j&31);
 const maskAll=new Int32Array(blocks).fill(-1);if(T.length%32)maskAll[blocks-1]=(1<<(T.length%32))-1;
 const deg=new Int8Array(n);
 function checkI(I,mask,sum){
  const rem=uncost-sum;if(rem<0)return;
  const k0=rem===0?0:Math.floor((1+Math.sqrt(1+8*rem))/2),end=rem===0?1:k0;
  if(C[k0]!==rem)return;
  for(let k=k0;k<=end;k++){
   let can=F^I;for(let j=0;j<n;j++)if(deg[j]+k-1>cap[j])can&=~(1<<j);
   if(pop[can]<k)continue;
   function pick(pool,need,O){
    if(!need){
     stats.degreeChoices++;M.init(O);
     const uncovered=[];
     for(let b=0;b<blocks;b++)for(let bits=(badO[O*blocks+b]&mask[b])>>>0;bits;bits=(bits&(bits-1))>>>0)uncovered.push(T[32*b+31-Math.clz32(bits&-bits)]);
     if(!newH){if(!uncovered.length){stats.legal++;record({I,O,Holes:[],oldH,A:oldA+pop[I]+k});}return;}
     const allowance=cap.map((_,i)=>Math.min(...requirements.map(([a,b],j)=>Math.floor((budgets[j][i]-a*(deg[i]+(O>>i&1)*(k-1)))/(a+b)))));
     if(allowance.reduce((s,a)=>s+Math.min(a,newH),0)<2*newH)return;
     const pairs=[],index=new Int16Array(N).fill(-1);for(let a=0;a<n;a++)if(allowance[a])for(let b=0;b<a;b++)if(allowance[b]){
      const p=(1<<a)|(1<<b);if((O&p)===p||((I>>a&1)&&(R[a]>>b&1))||((I>>b&1)&&(R[b]>>a&1)))continue;index[p]=pairs.length;pairs.push([p,a,b]);}
     const used=new Uint8Array(pairs.length),picked=[];
     function cover(left,first,free){
      if(!left){if(!free.length){stats.legal++;record({I,O,Holes:picked.slice(),oldH,A:oldA+pop[I]+k});}return;}
      let options=null;
      if(free.length){const occupied=new Uint8Array(pairs.length);let packing=0;for(const t of free){let list=[],disjoint=true;for(let bits=t;bits;bits&=bits-1){const id=index[t^(bits&-bits)];if(id<0||used[id])continue;const d=pairs[id];if(allowance[d[1]]&&allowance[d[2]]){list.push(id);if(occupied[id])disjoint=false;}}if(!list.length)return;if(disjoint){if(++packing>left)return;for(const id of list)occupied[id]=1;}if(!options||list.length<options.length)options=list;}}
      else{options=[];for(let id=first;id<pairs.length;id++)if(!used[id])options.push(id);}
      const banned=[];
      for(const id of options){const [p,a,b]=pairs[id];if(used[id]||!allowance[a]||!allowance[b])continue;
        used[id]=1;picked.push(p);allowance[a]--;allowance[b]--;
        cover(left-1,free.length?0:id+1,free.filter(t=>(p&t)!==p));
        allowance[a]++;allowance[b]++;picked.pop();banned.push(id);
      }
      for(const id of banned)used[id]=0;
     }
     cover(newH,0,uncovered);return;
    }
    if(pop[pool]<need)return;for(let z=pool;z;z&=z-1){if(pop[z]<need)break;const b=z&-z;pick(z^b,need-1,O|b);}
   }
   pick(can,k,0);
  }
 }
 function chooseI(start,I,sum,bad){
  checkI(I,bad,sum);
  for(let j=start;j<n;j++){
   const ns=sum+D[j];if(ns>uncost)continue;
   deg[j]+=D[j];let good=deg[j]<=cap[j];for(let z=R[j];z;z&=z-1){const x=31-Math.clz32(z&-z);deg[x]++;if(deg[x]>cap[x])good=false;}
   if(good){const nb=new Int32Array(blocks);for(let g=0;g<blocks;g++)nb[g]=bad[g]&incomingBad[j][g];chooseI(j+1,I|(1<<j),ns,nb);}
   deg[j]-=D[j];for(let z=R[j];z;z&=z-1)deg[31-Math.clz32(z&-z)]--;
  }
 }
 if(cap.some(x=>x<0))return;chooseI(0,0,0,maskAll);
}
function restore(R,w,n){return {rows:[...R.map((r,i)=>r+(((w.I>>i)&1)<<n)),w.O],holes:[...w.oldH,...w.Holes.map(p=>p+(1<<n))]};}
function ordinaryWord(n,rows,holes){const hs=new Set(holes);let word='';for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const t=(1<<a)|(1<<b)|(1<<c),fork=[a,b,c].some(j=>(rows[j]&t)===(t^(1<<j)));if(fork&&hs.has(t))throw Error('fork/hole collision');word+=(!fork&&!hs.has(t))?'1':'0';}return word;}
function chunk(W,D,targets,E0,h0){const seen=new Map,first=Object.fromEntries(targets.map(h=>[h,{degreeChoices:0,legal:0}])),last=Object.fromEntries(targets.map(h=>[h,{degreeChoices:0,legal:0}])),examples=[];let mm=-1,M;
 for(const [i,...R] of D){if(i!==mm){M=prepareLift(model(11,W[i]));mm=i;}for(const h of targets){
  M.requirements=[[2,1,264-h-(2*E0-h0)],[1,0,28]];
  lift(M,R,h0,first[h],w=>{const r=restore(R,w,11),key=r.rows.join(',')+'/'+r.holes.sort((a,b)=>a-b).join(',');if(seen.has(key))return;seen.set(key,h);
   const p=prepareLift(model(12,ordinaryWord(12,r.rows,r.holes)));if(p.T.length!==132||r.holes.length!==h)throw Error('bad child');p.requirements=[[1,0,39]];
   lift(p,r.rows,h,last[h],v=>examples.push({rows:r.rows,holes:r.holes,I:v.I,O:v.O,added:v.Holes}),171,11,36);
  },132,h,132-h-95);
 }}
 return {directions:D.length,first,last,distinct:[...seen.values()].reduce((o,h)=>(o[h]=(o[h]||0)+1,o),{}),examples};}
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function tables(n){
  const pairs=[],full=(1<<n)-1;
  for(let m=0;m<=full;m++)if(pop(m)===2)pairs.push(m);
  const low=new Int32Array(full+1),high=new Int32Array(full+1);
  for(let mask=0;mask<=full;mask++)for(let i=0;i<pairs.length;i++)if((mask&pairs[i])===pairs[i]){
    if(i<26)low[mask]|=1<<i;else high[mask]|=1<<(i-26);
  }
  const byLow=Array.from({length:n},(_,i)=>low[full]^low[full^(1<<i)]);
  const byHigh=Array.from({length:n},(_,i)=>high[full]^high[full^(1<<i)]);
  return {n,pairs,full,low,high,byLow,byHigh,allLow:low[full],allHigh:high[full],count:sizes(n)};
}
function canonicalDirectedH(rows,holes){
  const n=rows.length,H=Array.from({length:n},(_,i)=>holes.filter(t=>t&(1<<i)).length), hp=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>holes.filter(t=>(t&(1<<i))&&(t&(1<<j))).length));
  let labels=rows.map((m,i)=>[pop(m),rows.filter(r=>r&(1<<i)).length,H[i]].join(","));
  function rank(s){const keys=[...new Set(s)].sort();const r=new Map(keys.map((x,i)=>[x,i]));return s.map(x=>r.get(x));}
  let colors=rank(labels);
  while(true){
    const next=rank(colors.map((c,i)=>[c,...colors.map((d,j)=>d+"/"+(i===j?3:(rows[i]>>j&1)?1:(rows[j]>>i&1)?2:0)+"/"+hp[i][j]).sort()].join("|")));
    const same=next.every((c,i)=>next.every((d,j)=>(c===d)===(colors[i]===colors[j])));
    colors=next;if(same)break;
  }
  const groups=Array.from({length:Math.max(...colors)+1},(_,c)=>colors.map((x,i)=>x===c?i:-1).filter(i=>i>=0));
  const order=[],map=Array(n);let best=null;
  function emit(){
    order.forEach((u,i)=>map[u]=i);
    const r=order.map(u=>vertices(rows[u]).reduce((a,v)=>a|(1<<map[v]),0));
    const t=holes.map(m=>vertices(m).reduce((a,v)=>a|(1<<map[v]),0)).sort((a,b)=>a-b);
    const z=String.fromCharCode(...r,...t);if(best===null||z<best)best=z;
  }
  function visit(g){if(g===groups.length){emit();return;}
    const q=groups[g];
    function choose(left){if(!left.length){visit(g+1);return;}
      for(const u of left){order.push(u);choose(left.filter(x=>x!==u));order.pop();}}
    choose(q);
  }visit(0);
  const packed=Array.from(best,c=>c.charCodeAt(0));return {key:best,rows:packed.slice(0,n),holes:packed.slice(n)};
}
function ordinaryFromRows(rows,holes){
  const n=rows.length,hs=new Set(holes),old=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const t=1<<i|1<<j|1<<k;
    if(!hs.has(t)&&[i,j,k].every(v=>(rows[v]&(t^(1<<v)))!==(t^(1<<v))))old.push(t);
  }return old;
}




function canonOrd(n,edges){
 const tr=edges.map(vertices),pc=Array.from({length:n},()=>new Uint8Array(n)),degree=Array(n).fill(0),set=new Set(edges);
 for(const t of tr)for(const i of t){degree[i]++;for(const j of t)if(j!==i)pc[i][j]++;}
 const twins=Array.from({length:n},()=>Array(n).fill(false));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(degree[i]===degree[j]){
  const m=(1<<i)|(1<<j);twins[i][j]=twins[j][i]=edges.every(t=>!(t&(1<<i))||(t&(1<<j))||set.has(t^m));
 }
 function rank(a){const levels=Array.from(new Set(a)).sort(),map=new Map(levels.map((s,i)=>[s,i]));return a.map(s=>map.get(s));}
 let best=null,bestEdges=null;
 function search(colors){
  for(;;){
   const ts=Array.from({length:n},()=>[]);
   for(const t of tr)for(const i of t){const other=t.filter(x=>x!==i).map(x=>colors[x]);ts[i].push(Math.min(...other)*n+Math.max(...other));}
   const labels=colors.map((v,i)=>[v,pc[i].map((d,j)=>n*colors[j]+d).sort().join('.'),ts[i].sort((a,b)=>a-b).join('.')].join('|'));
   const next=rank(labels);if(new Set(next).size===new Set(colors).size){colors=next;break;}colors=next;
  }
  const groups=Array.from({length:Math.max(...colors)+1},(_,c)=>Array.from({length:n},(_,i)=>i).filter(i=>colors[i]===c));
  let branch=null;for(const g of groups)if(g.length>1&&!g.every(j=>j===g[0]||twins[g[0]][j])&&(!branch||g.length<branch.length))branch=g;
  if(branch){const prev=[];for(const j of branch)if(!prev.some(k=>twins[k][j])){prev.push(j);const next=colors.slice();next[j]=n;search(next);}return;}
  const order=groups.flat(),ren=Array(n);order.forEach((v,j)=>ren[v]=1<<j);
  const arr=tr.map(t=>ren[t[0]]|ren[t[1]]|ren[t[2]]).sort((a,b)=>a-b),key=String.fromCharCode(...arr);
  if(best===null||key<best){best=key;bestEdges=arr;}
 }
 search(rank(degree));return {key:best,holes:bestEdges};
}

function collect132(W,D,E,H){
let ms=-1,M,legal=0,choices=0,dirCount=0;const classes=new Map;for(const [i,...R] of D){
 if(i!==ms){M=prepareLift(model(11,W[i]));M.requirements=[[2,1,256-(2*E-H)]];ms=i;}
 const q={legal:0,degreeChoices:0};lift(M,R,H,q,w=>{const v=restore(R,w,11),ord=ordinaryFromRows(v.rows,v.holes);if(ord.length!==132)throw Error('132 count');const c=canonOrd(12,ord);if(!classes.has(c.key)){const T=new Set(c.holes);let wr='';for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let d=b+1;d<12;d++)wr+=T.has((1<<a)|(1<<b)|(1<<d))?'1':'0';classes.set(c.key,wr);}},132,8,29);
 legal+=q.legal;choices+=q.degreeChoices;dirCount++;
}return {E,H,legal,choices,dirCount,words:[...classes.values()].sort()};
}