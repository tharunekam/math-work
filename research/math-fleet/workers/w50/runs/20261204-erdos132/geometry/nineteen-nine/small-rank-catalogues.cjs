'use strict';
function subsets(n,k){const out=[],p=[];function go(j){if(p.length===k){out.push(p.slice());return;}for(let i=j;i<n;i++){p.push(i);go(i+1);p.pop();}}go(0);return out;}
function maps(n){
  const E=subsets(n,2),idx=Array.from({length:n},()=>Array(n));E.forEach(([i,j],k)=>idx[i][j]=idx[j][i]=k);
  const p=[],out=[];function go(mask){if(p.length===n){out.push(E.map(([i,j])=>idx[p[i]][p[j]]));return;}
    for(let i=0;i<n;i++)if(!(mask>>i&1)){p.push(i);go(mask|1<<i);p.pop();}}go(0);return out;
}
const perms={5:maps(5),6:maps(6)};
function normalized(w){
  const ren=new Int8Array(8).fill(-1);let q=0,k=0;
  for(const b of w){if(ren[b]<0)ren[b]=q++;k=7*k+ren[b];}return k;
}
function canon(w,n){
  const ren=new Int8Array(8),cur=new Int8Array(w.length),best=new Int8Array(w.length).fill(9);
  for(const p of perms[n]){ren.fill(-1);let q=0,diff=0;
    for(let i=0;i<w.length;i++){const b=w[p[i]];if(ren[b]<0)ren[b]=q++;cur[i]=ren[b];if(!diff)diff=cur[i]-best[i];if(diff>0)break;}
    if(diff<0)best.set(cur);
  }
  let x=0;for(const c of best)x=7*x+c;return x;
}
function table(five,six){return {five:[...new Set(five.map(w=>canon(w,5)))].sort((a,b)=>a-b),six:[...new Set(six.map(w=>canon(w,6)))].sort((a,b)=>a-b)};}
function prepare(n,data,limitFive=12,limitSix=3){
  const E=subsets(n,2),idx=Array.from({length:n},()=>Array(n)),sys=[],known={5:new Set(data.five),6:new Set(data.six)},memo={5:new Map(),6:new Map()};
  E.forEach(([i,j],k)=>idx[i][j]=idx[j][i]=k);
  if(known[5].size!==922||known[6].size!==20229)throw Error('incomplete catalogue');
  const pop=Array.from({length:256},(_,m)=>{let z=0;for(;m;m&=m-1)z++;return z;});
  for(const k of [5,6])for(const a of subsets(n,k))sys.push({k,e:subsets(k,2).map(([i,j])=>idx[a[i]][a[j]])});
  function accepts(w,k){
    if(new Set(w).size>6)return true;
    const raw=normalized(w),m=memo[k];if(m.has(raw))return m.get(raw);
    const b=known[k].has(canon(w,k));if(m.size<400000)m.set(raw,b);return b;
  }
  function test(d){
    let changed=false;
    for(const {k,e} of sys){
      let size=1;const cap=k===5?limitFive:limitSix;for(const j of e){size*=pop[d[j]];if(size>cap)break;}if(size>cap)continue;
      const support=e.map(()=>0),m=e.map(i=>d[i]),w=Array(e.length).fill(0);
      function go(t){if(t===m.length){if(accepts(w,k))for(let j=0;j<w.length;j++)support[j]|=1<<w[j];return;}
        for(let f=m[t];f;f&=f-1){w[t]=31-Math.clz32(f&-f);go(t+1);}}
      go(0);
      if(support.some(x=>!x))return {ok:false,rule:'catalogue-'+k+'-point-core'};
      for(let j=0;j<e.length;j++)if(support[j]!==m[j]){d[e[j]]=support[j];changed=true;}
    }return {ok:true,changed};
  }
  return {test,accepts};
}
module.exports={canon,table,prepare};
if(require.main===module){const fs=require('node:fs');const files=process.argv.slice(2);console.log(JSON.stringify(table(...files.map(f=>JSON.parse(fs.readFileSync(f,'utf8')).patterns))));}
