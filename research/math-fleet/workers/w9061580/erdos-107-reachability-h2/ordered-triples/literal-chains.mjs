function directFormula(n=16) {
  const clauses=[],ids=new Map(), chains=new Map(), emitted=new Set(), stats={};
  function choose(k,start=0,t=[]){if(!k)return [t];const out=[];for(let i=start;i<=n-k;i++)out.push(...choose(k-1,i+1,t.concat(i)));return out;}
  const tri=choose(3);
  for(const t of tri)ids.set('o'+t.join(','),ids.size+1);
  for(const k of [3,4,5,6])chains.set(k,choose(k).map(t=>({a:t[0],b:t.at(-1),s:t.slice(0,-2).map((_,i)=>ids.get('o'+t.slice(i,i+3).join(',')))})));
  function put(row,group){
    const xs=[...new Set(row)].sort((a,b)=>a-b);
    if(xs.some(v=>xs.includes(-v)))return;
    const key=xs.join(',');if(emitted.has(key))return;emitted.add(key);clauses.push(xs);stats[group]=(stats[group]??0)+1;
  }
  for(const t of chains.get(5))put(t.s.map(v=>-v),'noPositiveFive');
  for(const t of chains.get(6))put(t.s,'noNegativeSix');
  for(const [k,l] of [[4,4],[3,5]]){
    const groups=new Map();for(const t of chains.get(l)){const key=n*t.a+t.b;if(!groups.has(key))groups.set(key,[]);groups.get(key).push(t);}
    for(const p of chains.get(k))for(const q of groups.get(n*p.a+p.b)??[])put([...p.s.map(v=>-v),...q.s],'separate'+k+l);
  }
  return {vars:ids.size,clauses,ids,stats};
}
function violations(n,table){
  let id=0;const signs=new Map();
  const key=(a,b,c)=>(a*n+b)*n+c;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)signs.set(key(a,b,c),Number(table[id++]));
  if(table.length!==id||!/^[01]+$/.test(table))throw Error('bad table');
  const S=(a,b,c)=>signs.get(key(a,b,c));let badPackets=0;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
    const p=[S(a,b,c),S(a,b,d),S(a,c,d),S(b,c,d)];
    if(p.slice(1).filter((v,i)=>v!==p[i]).length>1)badPackets++;
  }
  const ep=Array.from({length:7},()=>[new Uint32Array(n*n),new Uint32Array(n*n)]);
  function extend(t,sign){if(t.length>=3)ep[t.length][sign][n*t[0]+t.at(-1)]++;
    if(t.length===6)return;
    for(let v=t.at(-1)+1;v<n;v++){if(S(t.at(-2),t.at(-1),v)===sign)extend([...t,v],sign);}
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){extend([a,b],0);extend([a,b],1);}
  const sum=a=>a.reduce((x,y)=>x+y,0),covered=(p,q)=>ep[p][1].reduce((s,k,i)=>s+k*ep[q][0][i],0);
  return {positive5:sum(ep[5][1]),negative6:sum(ep[6][0]),separate44:covered(4,4),separate35:covered(3,5),badPackets,central:[S(6,7,8),S(6,7,9),S(6,8,9),S(7,8,9)].join('')};
}
function verifyCube(C,base,free,n){
  const S=new Set(free); if(base.length!==C.vars||new Set(base).size!==2||!(/^[01]+$/).test(base))throw Error('Orientation bits');
  if(free.length!==S.size||free.some(x=>x<1||x>C.vars))throw Error('Free indices');
  for(const row of C.clauses)if(!row.some(l=>!S.has(Math.abs(l)) && (base[Math.abs(l)-1]==='1')===(l>0)))throw Error('Uncovered chain prohibition');
  const bad=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
    const ids=[[a,b,c],[a,b,d],[a,c,d],[b,c,d]].map(t=>C.ids.get('o'+t.join(',')));
    if(ids.some(v=>S.has(v)))continue;
    const signs=ids.map(v=>base[v-1]);if(signs.slice(1).filter((s,i)=>s!==signs[i]).length>1)bad.push([a,b,c,d,signs.join('')]);
  }
  return bad;
}
export {directFormula,violations,verifyCube};
