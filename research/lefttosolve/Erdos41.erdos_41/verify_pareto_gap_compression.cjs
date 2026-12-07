'use strict';

function verifyGapCompression(rankRows){
  const triplesCache=new Map();
  function multisets(n,h){
    const key=n+','+h;
    if(triplesCache.has(key))return triplesCache.get(key);
    const list=[],sites=[];
    function rec(start){
      if(sites.length===h){list.push(sites.slice());return;}
      for(let i=start;i<n;i++){sites.push(i);rec(i);sites.pop();}
    }
    rec(0);triplesCache.set(key,list);return list;
  }
  function firstCollision(row,h){
    const seen=new Map();
    for(const w of multisets(row.length,h)){
      let sum=0;for(const i of w)sum+=row[i];
      if(seen.has(sum))return [w,seen.get(sum)];
      seen.set(sum,w);
    }
    return null;
  }
  const sharp=[];
  for(let h=2;h<=28;h++){
    const original=[0,h-1,2*h-1], shortened=[0,h-1,h];
    if(firstCollision(original,2*h-2)||!firstCollision(original,2*h-1)||
       !firstCollision(shortened,h))throw Error('sharpness');
    sharp.push(h);
  }
  const ranks=[];
  for(const {rank,rows} of rankRows){
    const data={rank,rows:rows.length,cutAnchorPairs:0,k1:0,k2:0,alsoB4:0};
    for(const row of rows){
      if(firstCollision(row,3)||!firstCollision(row,5))throw Error('Pareto order prediction');
      if(!firstCollision(row,4))data.alsoB4++;
      for(let cut=1;cut<row.length;cut++){
        const gap=row[cut]-row[cut-1];
        for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++){
          const d=row[j]-row[i];
          if((i<cut)!==(j<cut)||d>=gap)continue;
          const next=row.map((x,r)=>x-(r>=cut?d:0));
          if(next.some((x,r)=>r>0&&x<=next[r-1]))throw Error('order');
          const uv=firstCollision(next,3);
          if(!uv)throw Error('strict validated Pareto improvement');
          let [u,v]=uv;
          const upper=w=>w.reduce((s,t)=>s+(t>=cut),0);
          if(upper(u)<upper(v))[u,v]=[v,u];
          const k=upper(u)-upper(v);
          const oldSum=w=>w.reduce((s,t)=>s+row[t],0);
          if(k!==1&&k!==2)throw Error('side imbalance');
          if(oldSum(u)-oldSum(v)!==k*d)throw Error('old discrepancy');
          const a=u.concat(Array(k).fill(i)),b=v.concat(Array(k).fill(j));
          if(oldSum(a)!==oldSum(b)||upper(a)-upper(b)!==k)throw Error('padded relation');
          data.cutAnchorPairs++;data[k===1?'k1':'k2']++;
        }
      }
    }
    ranks.push(data);
  }
  return {status:'PASS',sharpOrders:sharp,ranks};
}

function rankRowsFromLast(source){
  const full=source.basis.map(s=>source.prefix.concat(s));
  const parents=[...new Map(full.map(r=>[r.slice(0,-1).join(','),r.slice(0,-1)])).values()];
  const prior=parents.filter(r=>!parents.some(p=>p!==r&&p.every((v,i)=>v<=r[i])));
  return [{rank:source.rank-1,rows:prior},{rank:source.rank,rows:full}];
}
if(require.main===module){
  const fs=require('node:fs');
  const input=JSON.parse(fs.readFileSync(process.argv[2]||'global-normalized-pareto-rank8.json','utf8'));
  console.log(JSON.stringify(verifyGapCompression(rankRowsFromLast(input)),null,2));
}
module.exports={verifyGapCompression,rankRowsFromLast};

