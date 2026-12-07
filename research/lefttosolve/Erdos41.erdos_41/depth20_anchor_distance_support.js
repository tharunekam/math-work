'use strict';

function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function price(row){
  let num=0,den=1;
  for(let i=0;i<row.length;++i) {
    const cube=(i+1)**3;
    if(row[i]*den>num*cube){num=row[i];den=cube;}
  }
  const g=gcd(num,den);
  return [num/g,den/g];
}

function anchorSweep(sources,config,initial){
  const rank=20, state={...config,anchorPairs:0,viableSupports:0,nodes:0,improvements:[]};
  let cutoff=initial.slice();
  function deadlines(){return Array.from({length:rank},(_,i)=>Math.floor((cutoff[0]*(i+1)**3-1)/cutoff[1]));}
  let caps=deadlines();
  const seen=new Uint8Array(3*caps[rank-1]+1);
  function root(points,meta){
    const row=[0], pairs=[0], added=[];
    seen[0]=1;
    function descend(at){
      ++state.nodes;
      const k=row.length;
      if(k===rank) {
        cutoff=price(row);caps=deadlines();
        state.improvements.push({price:cutoff,row:row.slice(),...meta});
        return;
      }
      for(let j=at;j+rank-k<=points.length;++j){
        const x=points[j];
        if(x>caps[k])break;
        let potential=true;
        for(let t=1;k+t<rank;++t)if(points[j+t]>caps[k+t]){potential=false;break;}
        if(!potential)break;
        const previous=added.length;
        let ok=true;
        function add(sum){
          if(seen[sum]){ok=false;return;}
          seen[sum]=1;added.push(sum);
        }
        for(let t=0;ok&&t<pairs.length;++t)add(x+pairs[t]);
        for(let t=0;ok&&t<k;++t)add(2*x+row[t]);
        if(ok)add(3*x);
        if(ok){
          const plen=pairs.length;
          for(const a of row)pairs.push(x+a);
          pairs.push(2*x);row.push(x);
          descend(j+1);
          row.pop();pairs.length=plen;
        }
        while(added.length>previous)seen[added.pop()]=0;
      }
    }
    descend(1);seen[0]=0;
  }
  const lookup=new Map(), supports=[];
  for(let i=0;i<sources.length;++i){
    const A=sources[i][1];
    for(const anchor of A){
      const row=[...new Set(A.map(v=>Math.abs(v-anchor)))].sort((a,b)=>a-b);
      const key=row.join(',');
      if(!lookup.has(key)){lookup.set(key,supports.length);supports.push({i,anchor,row});}
    }
  }
  state.distinctAnchorSupports=supports.length;
  for(let a=config.first;a<Math.min(config.end,supports.length);++a)for(let b=a;b<supports.length;++b){
    ++state.anchorPairs;
    const A=supports[a].row,B=supports[b].row,points=[];
    let i=0,j=0;
    while(i<A.length||j<B.length){
      const x=i<A.length?A[i]:Infinity,y=j<B.length?B[j]:Infinity;
      const v=Math.min(x,y);
      if(v>caps[rank-1])break;
      points.push(v);if(x===v)++i;if(y===v)++j;
    }
    if(points.length<rank||caps.some((v,k)=>points[k]>v))continue;
    ++state.viableSupports;
    root(points,{source1:supports[a].i,anchor1:supports[a].anchor,source2:supports[b].i,anchor2:supports[b].anchor});
  }
  return {...state,final:cutoff};
}

if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs');
  const [receipt,cfg]=process.argv.slice(2);
  const input=JSON.parse(fs.readFileSync(receipt,'utf8'));
  const options=JSON.parse(fs.readFileSync(cfg,'utf8'));
  console.log(JSON.stringify(anchorSweep(input.source_rows,options,options.initial||[1111,1125]),null,2));
}

