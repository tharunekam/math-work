function localRankOne() {
  const digit=(x,i)=>Math.floor(x/3**i)%3;
  const enc=a=>a.reduce((s,v,i)=>s+v*3**i,0);
  const vec=(x,n)=>Array.from({length:n},(_,i)=>digit(x,i));
  const plus=(x,y,n)=>enc(vec(x,n).map((a,i)=>(a+digit(y,i))%3));
  const neg=(x,n)=>enc(vec(x,n).map(a=>(3-a)%3));
  const norm=(x,n)=>vec(x,n).find(a=>a!==0)===2?neg(x,n):x;
  const hs=Array.from({length:26},(_,i)=>i+1).filter(x=>norm(x,3)===x);
  const pos=new Map(hs.map((x,i)=>[x,i]));
  const qds=[];
  for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++)for(let m=k+1;m<13;m++){let s=[hs[i],hs[j],hs[k],hs[m]],ok=true;for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)for(const v of [plus(s[a],s[b],3),plus(s[a],neg(s[b],3),3)])if(s.includes(norm(v,3)))ok=false;if(ok)qds.push({m:(1<<i)|(1<<j)|(1<<k)|(1<<m),s});}
  const points=[], labels=new Map();
  for(let w=0;w<27;w++)for(let a=0;a<3;a++){const x=(w-w%3)+((w%3+3-a*a%3)%3)+27*a;points.push(x);labels.set(x,w);}
  const full=(1<<27)-1,adj=Array.from({length:27},(_,i)=>full^(1<<i)),tr=Array.from({length:27},()=>new Uint32Array(27).fill(full)),ban=Array.from({length:27},()=>new Uint16Array(27)),good=Array(27).fill(true);
  for(let i=0;i<81;i++)for(let j=i+1;j<81;j++){const x=points[i],y=points[j],a=labels.get(x),b=labels.get(y);
    const z=neg(plus(x,y,4),4),c=labels.get(z);
    if(c===undefined)throw Error("third physical point");
    if(a===b&&b===c)good[a]=false;
    else if(a===b||a===c||b===c){const p=a===b?c:a===c?b:a,q=a===b?a:a===c?a:b;adj[p]&=~(1<<q);adj[q]&=~(1<<p);}
    else{tr[a][b]&=~(1<<c);tr[b][a]&=~(1<<c);tr[a][c]&=~(1<<b);tr[c][a]&=~(1<<b);tr[b][c]&=~(1<<a);tr[c][b]&=~(1<<a);}
    const diff=plus(x,neg(y,4),4);if(diff>0&&diff<27){const h=pos.get(norm(diff,3));ban[a][b]|=1<<h;ban[b][a]|=1<<h;}
  }
  const counts=qds.map(()=>Array(10).fill(0)),rows=[];
  for(let qi=0;qi<qds.length;qi++){
    const h=qds[qi].m;let cand=0;for(let i=0;i<27;i++)if(good[i]&&!(ban[i][i]&h))cand|=1<<i;
    const chosen=[];
    function dfs(av){counts[qi][chosen.length]++;while(av){const v=av&-av,i=31-Math.clz32(v);av^=v;if(chosen.some(j=>ban[i][j]&h))continue;let cc=av&adj[i];for(const j of chosen)cc&=tr[i][j];chosen.push(i);dfs(cc);chosen.pop();}}
    dfs(cand);
    const s=qds[qi].s;let type=s.includes(1)?"short":0;if(type!=="short")for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if([norm(plus(s[i],s[j],3),3),norm(plus(s[i],neg(s[j],3),3),3)].includes(1))type++;
    rows.push({q:s,type,counts:counts[qi]});
  }
  const hist={};for(const r of rows){let key=r.type+":"+r.counts.join(",");hist[key]=(hist[key]||0)+1;}
  return {quadrangles:qds.length,hist,rows};
}
console.log(JSON.stringify(localRankOne()));
