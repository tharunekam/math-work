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

function sweep(sources,config,initial){
  const rank=20, state={...config,transforms:0,viablePivots:0,nodes:0,improvements:[]};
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
  for(let i=config.sourceStart;i<config.sourceEnd;++i){
    const A=sources[i][1];
    if(A.length<rank)continue;
    for(let M=config.modulusStart;M<=config.modulusEnd;M+=config.modulusStep){
      for(const t of config.multipliers){
        if(gcd(M,Math.abs(t))!==1)continue;
        ++state.transforms;
        const U=[...new Set(A.map(v=>((t*v)%M+M)%M))].sort((a,b)=>a-b);
        if(U.length<rank)continue;
        const length=U.length;
        const ring=U.concat(U.map(x=>x+M));
        for(let pivot=0;pivot<length;++pivot){
          const base=ring[pivot]; let viable=true;
          for(let j=1;j<rank;++j){if(ring[pivot+j]-base>caps[j]){viable=false;break;}}
          if(!viable)continue;
          let end=pivot+rank;
          while(end<pivot+length&&ring[end]-base<=caps[rank-1])++end;
          const points=ring.slice(pivot,end).map(x=>x-base);
          ++state.viablePivots;
          root(points,{source:i,modulus:M,multiplier:t,pivot:base});
        }
      }
    }
  }
  return {...state,final:cutoff};
}

if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs');
  const [receipt,cfg]=process.argv.slice(2);
  const input=JSON.parse(fs.readFileSync(receipt,'utf8'));
  const options=JSON.parse(fs.readFileSync(cfg,'utf8'));
  console.log(JSON.stringify(sweep(input.source_rows,options,options.initial||[1111,1125]),null,2));
}
