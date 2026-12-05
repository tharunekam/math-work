// Enumerate potentially nonliftable binary 4-circuits on ten points by a smallest vertex link.
"use strict";
function degree(m){let n=0;while(m){m&=m-1;n++;}return n}
function members(m){const a=[];while(m){const lo=m&-m;a.push(31-Math.clz32(lo));m^=lo}return a}
function search(kind,N,stop,firstChoice=-1,ground=9){
 const ridges=[],top=[],ri=new Map;for(let s=0;s<(1<<ground);s++){if(degree(s)===4){ri.set(s,ridges.length);ridges.push(s)}if(degree(s)===5)top.push(s)}
 const row=top.map(t=>members(t).map(i=>ri.get(t^(1<<i)))),covers=ridges.map(()=>[]);row.forEach((rr,t)=>rr.forEach(r=>covers[r].push(t)));
 let initial,os;
 if(kind===8||kind===9){initial=6;let left=kind===8?3:7,right=63^left;os=ridges.filter(r=>(r&63)===r&&degree((63^r)&left)===1&&degree((63^r)&right)===1)}
 else{let inter=kind-10;if(inter<1||inter>3)throw Error("bad link");let p=31,q=(1<<inter)-1;for(let i=5;i<10-inter;i++)q|=1<<i;initial=10-inter;os=ridges.filter(r=>((r&p)===r)!==((r&q)===r))}
 const max=N-os.length,odd=new Set(os.map(r=>ri.get(r))),pending=new Set(odd),ban=new Uint8Array(top.length),H=[],occ=new Uint8Array(ridges.length);
 let nodes=0,found=0,minimal=0,lifted=0,open=0,cut=false;
 function terminal(){
  found++;const k=H.length;
  const even=[];for(let r=0;r<ridges.length;r++)if(occ[r]&&!(occ[r]%2)){let bits=0;const signs=[];for(let j=0;j<k;j++)if(row[H[j]].includes(r)){bits|=1<<j;let x=top[H[j]]^ridges[r];signs.push([j,degree(ridges[r]&(x-1))%2?-1:1])}even.push([bits,signs])}
  let rank=0;const piv=Array(k).fill(0);for(let [v] of even)while(v){let j=31-Math.clz32(v);if(!piv[j]){piv[j]=v;rank++;break}v^=piv[j]}
  if(rank!==k-1)return;minimal++;
  for(let m=0;m<(1<<k);m+=2)if(even.every(([_,terms])=>terms.reduce((s,[j,x])=>s+(m>>j&1?x:-x),0)===0)){lifted++;return}
  if(open++<8)console.log("unresolved",kind,N,H.map(t=>top[t]).join(","));
 }
 function toggle(r){if(pending.has(r))pending.delete(r);else pending.add(r)}
 function dfs(used){
  if(++nodes>stop){cut=true;return}const rem=max-H.length;if(pending.size>5*rem)return;
  if(!pending.size){terminal();return}
  const lim=1<<Math.min(ground,used+1);let best;let coverMin=0;const unmatched=[];
  for(const r of pending){
   if(unmatched.every(s=>degree(ridges[r]|ridges[s])>5)){unmatched.push(r);if(++coverMin>rem)return;}
   const options=covers[r].filter(t=>top[t]<lim&&!ban[t]);if(!options.length)return;
   if(!best||options.length<best.length)best=options;
  }
  for(let i=0;i<best.length;i++){
   let t=best[i];ban[t]=1;if(!H.length&&firstChoice>=0&&i!==firstChoice)continue;
   H.push(t);for(const r of row[t]){occ[r]++;toggle(r)}
   dfs(Math.max(used,32-Math.clz32(top[t])));
   for(const r of row[t]){occ[r]--;toggle(r)}H.pop();if(cut)break;
  }for(const t of best)ban[t]=0;
 }
 dfs(initial);return {ground,kind,N,firstChoice,link:os.length,nodes,cut,terminal:found,circuits:minimal,lifted,open};
}
if(typeof module!=="undefined"&&require.main===module){const [k,n,stop,p,ground]=process.argv.slice(2).map(Number);console.log(search(k,n,stop,p??-1,ground??9))}
