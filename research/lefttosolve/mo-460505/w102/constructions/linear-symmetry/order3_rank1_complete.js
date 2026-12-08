function rankOneAllTypes(type) {
  const q=type==="short"?[1,22,7,25]:type==="double"?[13,22,16,25]:[13,22,7,25];
  const D=Array.from({length:27},(_,x)=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)%3]);
  const enc=a=>a[0]+3*a[1]+9*a[2], add=(a,b)=>enc(D[a].map((x,i)=>(x+D[b][i])%3)), neg=a=>enc(D[a].map(x=>(3-x)%3)), norm=a=>D[a].find(x=>x!==0)===2?neg(a):a;
  const h0secants=q.includes(1)?"short":q.reduce((s,a,i)=>s+q.slice(i+1).filter(b=>[norm(add(a,b)),norm(add(a,neg(b)))].includes(1)).length,0);
  if(h0secants!==(type==="short"?"short":type==="double"?2:1))throw Error("wrong quadrangle");
  const physical=(l,a,p)=>[(D[l][0]+3-a*a%3)%3,(D[l][1]+a*(p%3))%3,(D[l][2]+a*Math.floor(p/3))%3,a,p%3,Math.floor(p/3)];
  const thirdLabel=(x,y,p)=>{const v=x.map((z,i)=>(6-z-y[i])%3),a=v[3];if(v[4]!==p%3||v[5]!==Math.floor(p/3))throw Error("bad p");return enc([(v[0]+a*a)%3,(v[1]+6-a*(p%3))%3,(v[2]+6-a*Math.floor(p/3))%3]);};
  const local=Array.from({length:27},()=>new Uint32Array(27));
  for(let x=0;x<27;x++)for(let y=0;y<27;y++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){if(x===y&&a===b)continue;local[x][y]|=1<<thirdLabel(physical(x,a,0),physical(y,b,0),0);}
  const rows=Array.from({length:6},()=>[]),sel=[];
  function rec(st,m){rows[sel.length].push({s:sel.slice(),m});if(sel.length===5)return;for(let a=st;a<27;a++){let v=m|(1<<a),ok=true;if(local[a][a]&v)continue;for(const b of sel){if(q.includes(norm(add(a,neg(b))))||(local[a][b]&v)||(local[b][b]&(1<<a)))ok=false;for(const c of sel)if(local[b][c]&(1<<a))ok=false;}if(ok){sel.push(a);rec(a+1,v);sel.pop();}}}
  rec(0,0);
  const sets=rows[4].map(r=>r.s),masks=rows[4].map(r=>r.m),n=sets.length,W=Math.ceil(n/32),full=(1<<27)-1;
  if(n!==(type==="short"?945:type==="double"?324:432))throw Error("local domain "+n);
  const ds=[1,3,4,7],tables=[],caches=[],rel=[],largeTests=[];
  function ids27(v){const a=[];while(v){const z=v&-v;a.push(31-Math.clz32(z));v^=z;}return a;}
  const index=new Map(masks.map((m,i)=>[m,i]));
  for(const p of ds){
    const p2=(3-p%3)%3+3*((3-Math.floor(p/3))%3),bad=Array.from({length:27},()=>new Uint32Array(27));
    for(let x=0;x<27;x++)for(let y=0;y<27;y++)for(let a=0;a<3;a++)for(let b=0;b<3;b++)bad[x][y]|=1<<thirdLabel(physical(x,a,0),physical(y,b,p),p2);
    const forb=(s,t)=>{let m=0;for(const a of s)for(const b of t)m|=bad[a][b];return m;};
    // Exact upper bound: a triple of total at least 13 contains a triple
    // of total 13 with sorted sizes (5,5,3) or (5,4,4).
    let checks=0,violations=0;
    for(const [a,b,c] of [[5,5,3],[5,4,4]])for(const x of rows[a])for(const y of rows[b]){const f=forb(x.s,y.s);for(const z of rows[c]){checks++;if(!(f&z.m))violations++;}}
    if(violations)throw Error("line capacity violated "+violations);largeTests.push(checks);
    const tab=new Uint32Array(n*n),cache=new Map();let count=0;
    function choices(av){
      let val=cache.get(av);if(val!==undefined)return val;
      const a=ids27(av);val=[];
      if(a.length>=4){
        const cnt=a.length*(a.length-1)*(a.length-2)*(a.length-3)/24;
        if(cnt<n)for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)for(let m=k+1;m<a.length;m++){let id=index.get((1<<a[i])|(1<<a[j])|(1<<a[k])|(1<<a[m]));if(id!==undefined)val.push(id);}
        else for(let i=0;i<n;i++)if((masks[i]&av)===masks[i])val.push(i);
      }
      const v=Uint16Array.from(val);cache.set(av,v);return v;
    }
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){const av=full^forb(sets[i],sets[j]);tab[i*n+j]=av;count+=choices(av).length;}
    tables.push(tab);caches.push(cache);rel.push(count);
  }
  const lines=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++)if(add(add(3*i,3*j),3*k)===0)lines.push([i,j,k,ds.indexOf(norm(add(3*j,neg(3*i)))/3)]);
  const all=new Uint32Array(W);for(let i=0;i<n;i++)all[i>>5]|=1<<(i&31);
  const anchor=new Uint32Array(W);for(let i=0;i<n;i++)if(masks[i]&1)anchor[i>>5]|=1<<(i&31);
  const ids=a=>{const s=[];for(let w=0;w<W;w++){let v=a[w];while(v){const z=v&-v;s.push(32*w+31-Math.clz32(z));v=(v^z)>>>0;}}return s;};
  const one=i=>{const a=new Uint32Array(W);a[i>>5]=1<<(i&31);return a;},eq=(a,b)=>a.every((x,i)=>x===b[i]);
  function prop(dom){
    let change=true;while(change){change=false;const lists=dom.map(ids);if(lists.some(x=>!x.length))return false;
      for(const [i,j,k,h] of lines){const vs=[i,j,k].sort((a,b)=>lists[a].length-lists[b].length);if(lists[vs[0]].length!==1)continue;
        const a=lists[vs[0]][0],B=vs[1],Z=vs[2],s1=new Uint32Array(W),s2=new Uint32Array(W);
        for(const b of ids(dom[B])){let yes=false;const cand=caches[h].get(tables[h][a*n+b]);for(const z of cand)if(dom[Z][z>>5]&(1<<(z&31))){yes=true;s2[z>>5]|=1<<(z&31);}if(yes)s1[b>>5]|=1<<(b&31);}
        if(!s1.some(x=>x)||!s2.some(x=>x))return false;if(!eq(s1,dom[B])){dom[B]=s1;change=true;lists[B]=ids(s1);}if(!eq(s2,dom[Z])){dom[Z]=s2;change=true;lists[Z]=ids(s2);}
      }
    }return true;
  }
  const A=[0,1,3],stats=[0,0,0,0],passed=[0,0,0,0],dom=Array.from({length:9},(_,i)=>A.includes(i)?anchor.slice():all.slice());
  let survivors=0;
  function dfs(d,dep){stats[dep]++;if(!prop(d))return;passed[dep]++;if(dep===3){survivors++;return;}const p=A[dep];for(const a of ids(d[p])){const t=d.slice();t[p]=one(a);dfs(t,dep+1);}}
  dfs(dom,0);if(survivors)throw Error("nonzero surviving anchors "+survivors);
  return {type,quadrangle:q,h0secants,localCounts:rows.map(x=>x.length),lineCapacityUpper:12,exactSize13Checks:largeTests,allowedOrderedTriples:rel,anchorDomain:ids(anchor).length,stats,passed,survivors,cacheSizes:caches.map(x=>x.size)};
}
console.log(JSON.stringify(rankOneAllTypes(process.argv[2])));
