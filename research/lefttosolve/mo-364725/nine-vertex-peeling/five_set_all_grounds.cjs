"use strict"; 
function size(m){let n=0;while(m){m&=m-1;n++;}return n}
function bits(m){let a=[];while(m){let t=m&-m;a.push(31-Math.clz32(t));m^=t;}return a}
function faces(v,k){let a=[];for(let m=0;m<1<<v;m++)if(size(m)===k)a.push(m);return a}
function key(rows,gr){
 const U=rows.reduce((x,y)=>x|y,0),vs=bits(U), pair=vs.map(i=>vs.map(j=>i===j?0:rows.filter(s=>(s>>i&1)&&(s>>j&1)).length));
 let C=vs.map(i=>rows.filter(s=>s>>i&1).length),old=0;
 while(true){const sig=vs.map((_,i)=>C[i]+":"+pair[i].map((w,j)=>w+":"+C[j]).sort().join(","));
 const uniq=[...new Set(sig)].sort();const next=sig.map(s=>uniq.indexOf(s));
 C=next;if(uniq.length===old)break;old=uniq.length;}
 const groups=[];for(let j=0;j<vs.length;j++){let l=C[j];if(!groups[l])groups[l]=[];groups[l].push(vs[j]);}
 const set=new Set(rows), same=(a,b)=>rows.every(s=>((s>>a^s>>b)&1)===0||set.has(s^(1<<a)^(1<<b)));
 let min=null,map=Array(gr).fill(0);
 function rec(g,pos){
  if(g===groups.length){const a=rows.map(s=>bits(s).reduce((z,v)=>z|map[v],0)).sort((x,y)=>x-y).map(x=>String.fromCharCode(512+x)).join("");
    if(min===null||a<min)min=a;return;}
  const bag=groups[g];function part(l,remaining){if(!remaining.length){rec(g+1,l);return}
   const tried=[];for(let j=0;j<remaining.length;j++){const v=remaining[j];if(tried.some(w=>same(v,w)))continue;tried.push(v);map[v]=1<<l;part(l+1,remaining.filter((_,i)=>i!==j));}}
  part(pos,bag);
 }rec(0,0);return min;
}
function rowsFromKey(s){return Array.from(s,c=>c.charCodeAt(0)-512)}
function closedLinks(v,cap){
 // Connected closed tetrahedral components. While incomplete, one chosen singleton must gain a coface.
 const all=faces(v,4),states=Array.from({length:cap+1},()=>new Set),closed=[];
 states[1].add(key([15],v));
 for(let k=1;k<=cap;k++){
  for(const s of states[k]){const H=rowsFromKey(s),used=H.reduce((x,y)=>x|y,0),nr=new Map;
   for(let t of H)for(let i of bits(t)){let r=t^(1<<i);nr.set(r,(nr.get(r)||0)+1);}
   const singles=[...nr].filter(([_,n])=>n===1).map(([r])=>r);
   if(!singles.length)closed.push(H);
   if(k===cap||singles.length>4*(cap-k))continue;
   const lim=Math.min(1<<v,(used<<1)+2);
   const cand=all.filter(t=>t<lim&&!H.includes(t)&&(singles.length?(t&singles[0])===singles[0]:bits(t).some(j=>nr.has(t^(1<<j)))));
   for(const t of cand)states[k+1].add(key([...H,t],v));
  }
 }
 // Any closed disconnected L consists of two or more closed triangle-adjacency components;
 // combine every pair using all possible ground identifications, retaining only exact components.
 const merged=new Set(closed.map(h=>key(h,v)));let assemblies=closed;
 for(let count=2;count<=Math.floor(cap/5);count++){
  const next=new Set;
  for(const A of assemblies)for(const B of closed){if(A.length+B.length>cap)continue;
   const avail=bits(B.reduce((x,y)=>x|y,0)),map=[];const oldRows=new Set(A.flatMap(t=>bits(t).map(i=>t^(1<<i))));
   function perm(j,used){if(j===avail.length){
     const b=B.map(t=>bits(t).reduce((z,i)=>z|(1<<map[i]),0));
     if(b.some(t=>bits(t).some(i=>oldRows.has(t^(1<<i)))))return;
     next.add(key([...A,...b],v));return}
    for(let i=0;i<v;i++)if(!(used>>i&1)){map[avail[j]]=i;perm(j+1,used|(1<<i))}
   }perm(0,0);
  }assemblies=[...next].map(rowsFromKey);for(const x of next)merged.add(x);
 }return [...merged].map(rowsFromKey);
}
function closedCarrier(v,L,N,nodeCap){
 const q=v-1, ridge=faces(q,4),top=faces(q,5),ri=new Map(ridge.map((r,i)=>[r,i])),Lids=new Set(L.map(r=>ri.get(r))),rs=top.map(t=>bits(t).map(i=>ri.get(t^(1<<i)))),adj=ridge.map(()=>[]),H=[];
 rs.forEach((r,t)=>r.forEach(i=>adj[i].push(t)));let max=N-L.length,occ=new Uint8Array(ridge.length),unavailable=new Uint8Array(top.length);
 const pending=new Set(Lids);for(const r of pending)occ[r]=1;
 let nodes=0,cut=false,found=0,sample=[];
 const word=rs.map(R=>R.filter(r=>!Lids.has(r)).reduce((s,r)=>s|(1n<<BigInt(r)),0n)),piv=new Map;
 function dfs(used){
   if(++nodes>nodeCap){cut=true;return}
   if(!pending.size){found++;if(sample.length<4)sample.push(H.map(t=>top[t]));return}
   const left=max-H.length;if(pending.size>5*left)return;
   let choice=null,ind=[];const lim=1<<Math.min(q,used+1);
   for(const r of pending){
    if(ind.every(s=>size(ridge[s]|ridge[r])>5)){ind.push(r);if(ind.length>left)return}
    const c=adj[r].filter(t=>top[t]<lim&&!unavailable[t]);if(!c.length)return;if(!choice||c.length<choice.length)choice=c;
   }
   for(const t of choice){unavailable[t]=1;let w=word[t],j=0n;while(w){j=w&-w;if(!piv.has(j))break;w^=piv.get(j)}
    if(!w)continue;piv.set(j,w);H.push(t);
    for(const r of rs[t]){if(occ[r]===0)pending.add(r);else if(occ[r]===1)pending.delete(r);occ[r]++}
    dfs(Math.max(used,32-Math.clz32(top[t])));
    for(const r of rs[t]){occ[r]--;if(occ[r]===0)pending.delete(r);else if(occ[r]===1)pending.add(r)}
    H.pop();piv.delete(j);if(cut)break;
   }for(const t of choice)unavailable[t]=0;
 }
 dfs(32-Math.clz32(L.reduce((x,y)=>x|y,0)));
 return {v,N,L,nodes,cut,found,sample};
}
if(typeof module!=="undefined"&&require.main===module){
 const [N,budget]=process.argv.slice(2).map(Number);
 if(!(N>=17&&N<=30&&budget>0))throw Error("Expected a size cap 17..30 and positive visit cap");
 for(let v=7;v<=Math.floor(5*N/8);v++){
  const dmax=Math.min(Math.floor(5*N/v),faces(v-1,4).length);
  for(const L of closedLinks(v-1,dmax)){
   if(v>10&&L.length<8)continue;
   console.log(JSON.stringify(closedCarrier(v,L,N,budget)));
  }
 }
}

if (typeof module !== "undefined") module.exports = { faces, closedLinks };
