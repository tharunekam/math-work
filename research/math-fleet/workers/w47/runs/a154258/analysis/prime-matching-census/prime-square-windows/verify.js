function primeTable(n){
  const composite=new Uint8Array(n+1);
  composite[0]=1;composite[1]=1;
  for(let p=2;p*p<=n;p++)if(!composite[p])for(let k=p*p;k<=n;k+=p)composite[k]=1;
  return composite;
}
function window(m){
  const target=BigInt(m)**39n;let h=Math.ceil(Math.pow(m,39/50));
  while(BigInt(h)**50n<target)h++;
  while(h>1 && BigInt(h-1)**50n>=target)h--;
  return h;
}
function edges(D){
  const f=[0,1];while(f[f.length-1]<=D)f.push(f[f.length-1]+f[f.length-2]);
  const list=[],used=new Set();
  for(let t=2;t<=7&&t<f.length;t++)for(let s=8;s<f.length;s++){
    const u=f[s]+f[t]*f[t];if(u>D)break;
    if(!(f[s]%2||f[t]%2)||used.has(u))continue;
    used.add(u);list.push([s,t,u]);
  }
  return list;
}
function masks(n,graph,composite){
  const rows=Array(6).fill(0);
  for(const [s,t,u] of graph)if(!composite[n-u])rows[t-2]|=1<<(s-8);
  return rows;
}
function matching(rows){
  const mate=new Int8Array(16);mate.fill(-1);
  function augment(t,seen){
    let bits=rows[t];
    while(bits){const b=bits&-bits;bits-=b;const s=31-Math.clz32(b);
      if(seen[s])continue;seen[s]=1;
      if(mate[s]<0||augment(mate[s],seen)){mate[s]=t;return true}
    }
    return false;
  }
  let k=0;for(let t=0;t<rows.length;t++)if(augment(t,new Uint8Array(16)))k++;
  return k;
}
function minCover(rows){
  let best=6;
  for(let selected=0;selected<64;selected++){
    let remaining=0,score=0;
    for(let j=0;j<6;j++){if(selected&(1<<j))score++;else remaining|=rows[j]}
    while(remaining){remaining&=remaining-1;score++}
    if(score<best)best=score;
  }
  return best;
}
function run(low=128,high=4096){
  const composite=primeTable((high+1)*(high+1));
  const parts=[];let all=0;
  for(let m=low;m<=high;m++){if(composite[m])continue;
    const H=window(m),D=Math.floor(H/3),start=m*m+1,count=2*m;
    const graph=edges(D);if(graph.length && Math.max(...graph.map(e=>e[0]))>=24)throw Error("mask width");
    const levels=3, prefix=Array.from({length:6},()=>new Uint16Array(count+1));
    let audited=0,raw=0;
    for(let i=0;i<count;i++){
      const n=start+i,rows=masks(n,graph,composite),k=matching(rows);
      if(k!==minCover(rows))throw Error("duality at "+n);
      audited++;raw+=k;
      for(let l=0;l<levels;l++)for(let parity=0;parity<2;parity++){
        const q=prefix[2*l+parity];q[i+1]=q[i]+Number(k>=l+1 && n%2===parity);
      }
    }
    const mins=Array(6).fill(Infinity),at=Array(6).fill(-1);
    for(let i=0;i+H<=count;i++){
      for(let j=0;j<6;j++){const val=prefix[j][i+H]-prefix[j][i+D];if(val<mins[j]){mins[j]=val;at[j]=start+i}}
    }
    parts.push({m,H,D,offsets:graph.length,inputs:audited,windows:count-H+1,matching_sum:raw,minimum:mins,first_minimizer:at});all+=audited;
  }
  const dyadic=[];
  for(let a=128;a<=high;a*=2){
    const table=parts.filter(q=>a<=q.m&&q.m<2*a);
    if(!table.length)continue;
    dyadic.push({lo:a,hi:Math.min(2*a-1,high),roots:table.length,windows:table.reduce((s,r)=>s+r.windows,0),minimum:table[0].minimum.map((_,k)=>Math.min(...table.map(q=>q.minimum[k])))});
  }
  return {root_range:[low,high],interval_convention:"integer n in [a,a+H), prime retained in the same window; count only n >= a+D",column_order:["one_even","one_odd","two_even","two_odd","three_even","three_odd"],squared_indices:[2,7],ordinary_indices_min:8,prime_roots:parts.length,inputs_independently_matched_and_covered:all,windows:parts.reduce((s,r)=>s+r.windows,0),dyadic,rows:parts,exit:0};
}

console.log(JSON.stringify(run(128,4096)));
