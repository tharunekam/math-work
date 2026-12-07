function buildSearch(M, S, order, accept) {
  const place = Array.from({length:6}, () => Array(12).fill(-1));
  const differences = new Int16Array(6*6*12*10);
  for (let a=0;a<6;a++) for (let b=0;b<6;b++) if (a!==b) {
    const target=(a>>1)===(b>>1)?990:1023;
    for (let r=0;r<12;r++) if (M[r][a]&&M[r][b]) for(let d=0;d<10;d++) {
      let mask=0,ok=true;
      for(const x of S[r][a])for(const y of S[r][b]){
        const v=1<<((10+d+y-x)%10);if(mask&v)ok=false;mask|=v;
      }
      differences[10*((6*a+b)*12+r)+d]=ok&&(mask&target)===mask?mask:-1;
    }
  }
  const workspace=Array.from({length:6},()=>[new Uint16Array(12),new Int32Array(120),new Int32Array(120)]);
  let nodes=0,regular=0,stop=false;
  for(let r=0;r<12;r++) if(M[r][order[0]]) place[order[0]][r]=0;
  function layer(k){
    if(k===6){regular++;stop=accept(place);return;}
    const c=order[k],[domains,lo,hi]=workspace[k];domains.fill(0);
    const mateAlreadyPresent=order.slice(0,k).includes(c^1);
    let active=0,usedGauge=false;
    for(let r=0;r<12;r++)if(M[r][c]){
      active|=1<<r;let touchesOld=false;
      for(let j=0;j<k;j++)if(M[r][order[j]]){touchesOld=true;break;}
      const limit=!touchesOld?1:usedGauge?10:mateAlreadyPresent?5:1;
      if(touchesOld)usedGauge=true;
      for(let s=0;s<limit;s++){let low=0,high=0,ok=true;
        for(let j=0;j<k;j++){
          const p=order[j];if(!M[r][p])continue;
          const m=differences[10*((p*6+c)*12+r)+(s-place[p][r]+10)%10];
          if(m<0){ok=false;break;}
          if(j<3)low|=m<<(10*j);else high|=m<<(10*(j-3));
        }
        if(ok){domains[r]|=1<<s;lo[r*10+s]=low;hi[r*10+s]=high;}
      }
      if(!domains[r])return;
    }
    function assign(todo,usedLo,usedHi){
      nodes++;
      if(!todo){layer(k+1);return;}
      let remain=todo,best=-1,chosen=0,bound=11;
      while(remain){
        const bit=remain&-remain,r=31-Math.clz32(bit);remain^=bit;
        let mask=domains[r],values=0,n=0;
        while(mask){const x=mask&-mask,s=31-Math.clz32(x);mask^=x;
          if(!((usedLo&lo[10*r+s])||(usedHi&hi[10*r+s]))){values|=x;if(++n===bound)break;}
        }
        if(!n)return;
        if(n<bound){best=r;chosen=values;bound=n;}
      }
      const next=todo^(1<<best);
      while(chosen){
        const x=chosen&-chosen,s=31-Math.clz32(x);chosen^=x;place[c][best]=s;
        assign(next,usedLo|lo[10*best+s],usedHi|hi[10*best+s]);if(stop)return;
      }
      place[c][best]=-1;
    }
    assign(active,0,0);
  }
  layer(1);return{nodes,regular,stop};
}

function targetOrder(S,cache){
  const w=Array.from({length:6},()=>Array(6).fill(0));let least=Infinity,order=[];
  for(let c=0;c<6;c++)for(let d=0;d<c;d++){
    const target=(d>>1)===(c>>1)?990:1023;
    const coding=S.flatMap(r=>r[d].length&&r[c].length?[r[d].join('')+'-'+r[c].join('')]:[]).sort();
    const k=target+':'+coding.join('.');
    if(!cache.has(k)){
      let dp=new Uint32Array(1024);dp[0]=1;
      for(const v of coding){
        const [a,b]=v.split('-').map(q=>[...q].map(Number)),options=new Set;
        for(let s=0;s<10;s++){
          let m=0,ok=true;
          for(const x of a)for(const y of b){const t=1<<((10+y+s-x)%10);if(t&m)ok=false;m|=t;}
          if(ok&&(m&target)===m)options.add(m);
        }
        const next=new Uint32Array(1024);
        for(let i=0;i<1024;i++)if(dp[i])for(const m of options)if(!(i&m))next[i|m]+=dp[i];
        dp=next;
      }
      cache.set(k,dp[target]/(target===990?2:10));
    }
    const cost=cache.get(k);w[c][d]=w[d][c]=cost;if(cost<least){least=cost;order=[d,c];}
  }
  const left=[0,1,2,3,4,5].filter(j=>!order.includes(j));
  while(left.length){
    let chosen=0,low=Infinity;
    for(let i=0;i<left.length;i++){
      const s=order.reduce((p,j)=>p*Math.sqrt(1+w[j][left[i]]),1);
      if(s<low){chosen=i;low=s;}
    }
    order.push(left.splice(chosen,1)[0]);
  }
  return{order,least};
}

export {buildSearch,targetOrder};
