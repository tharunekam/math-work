/* n=15, labels 0 | 1..10 | 11..14 distinguish outgoing degree 4/5/6. */
function encode(data, extra={}) {
  const {v,M,tables,domains}=data, n=15, V=Array.from({length:n},(_,i)=>i);
  let variables=1;
  const clauses=[[1]], fresh=()=>++variables;
  function add(...terms){
    const s=new Set(terms);if(s.has(1)||[...s].some(x=>s.has(-x)))return;
    s.delete(-1);clauses.push([...s]);
  }
  function and(a,b){
    if(a===-1||b===-1||a===-b)return -1;
    if(a===1||a===b)return b;if(b===1)return a;
    const f=fresh();add(-f,a);add(-f,b);add(f,-a,-b);return f;
  }
  function or(xs){
    let s=[...new Set(xs)].filter(x=>x!==-1);
    if(s.includes(1))return 1;if(!s.length)return -1;if(s.length===1)return s[0];
    let t=fresh();for(let x of s)add(-x,t);add(-t,...s);return t;
  }
  function un(lits,need=lits.length){
    const cap=Math.min(need,lits.length);
    if(cap<=0)return [];
    const pos=lits.filter(x=>x===1).length;
    if(pos>=cap)return Array(cap).fill(1);
    const xs=lits.filter(x=>Math.abs(x)!==1),len=xs.length,m=Math.min(len,cap-pos);
    if(len<=1||!m)return Array(pos).fill(1).concat(xs.slice(0,m));
    const l=un(xs.slice(0,len>>1),m),r=un(xs.slice(len>>1),m),o=Array.from({length:m},fresh);
    for(let i=0;i<=l.length;i++)for(let j=0;j<=r.length&&i+j<=m;j++){
      if(i+j)add(o[i+j-1],...(i?[-l[i-1]]:[]),...(j?[-r[j-1]]:[]));
      if(i+j<m)add(-o[i+j],...(i<l.length?[l[i]]:[]),...(j<r.length?[r[j]]:[]));
    }
    return Array(pos).fill(1).concat(o);
  }
  function test(o,k){if(k<0||k>o.length)return [-1];return [...(k?[o[k-1]]:[]),...(k<o.length?[-o[k]]:[])];}
  const exact=(xs,k)=>{for(let l of test(un(xs,k+1),k))add(l);};
  const knownHigh=(i,j)=>{if(M)return M[j]&(1<<(i-11))?1:-1;if(!data.shell)return 0;let a=data.shell.every(s=>s[j]&(1<<(i-11))),b=data.shell.every(s=>!(s[j]&(1<<(i-11))));return a?1:b?-1:0;};
  const arc=V.map(i=>V.map(j=>i===j?-1:i===0?(v[j].inc[0]?1:-1):i>=11?(knownHigh(i,j)||fresh()):fresh()));
  for(let i of V)for(let j=i+1;j<n;j++)add(-arc[i][j],-arc[j][i]);
  for(let i of V){exact(arc[i],v[i].d);exact(V.slice(11).map(j=>arc[j][i]),v[i].inc[2]);exact(V.slice(1,11).map(j=>arc[j][i]),v[i].inc[1]);}
  if(extra.pinArcs)for(let i of V)for(let j of V)add(extra.pinArcs[i][j]?arc[i][j]:-arc[i][j]);
  if(domains)for(let i of V){
    const memo=new Map;
    function choose(k,ds){
      if(!ds.length)return -1;if(k===10)return 1;
      let key=k+':'+ds.map(x=>x>>k).join(',');
      if(memo.has(key))return memo.get(key);
      let b=arc[k+1][i],z=choose(k+1,ds.filter(m=>!(m&(1<<k)))),o=choose(k+1,ds.filter(m=>m&(1<<k)));
      const t=z===o?z:or([and(-b,z),and(b,o)]);
      memo.set(key,t);return t;
    }
    add(choose(0,domains[i]));
  }
  if(data.lexGroups)for(const group of data.lexGroups)for(let u=0;u<group.length;u++)for(let w=u+1;w<group.length;w++){
    const a=group[u],b=group[w],swap=x=>x===a?b:x===b?a:x;
    let prefix=1;
    if(data.shell||data.M){
      if(a>=11||b>=11)continue;
      for(let k=11;k<15;k++)prefix=and(prefix,or([and(arc[k][a],arc[k][b]),and(-arc[k][a],-arc[k][b])]));
    }
    for(const i of V)for(const j of V){
      const x=arc[i][j],y=arc[swap(i)][swap(j)];if(x===y)continue;
      add(-prefix,-x,y);
      prefix=and(prefix,or([and(x,y),and(-x,-y)]));
    }
  }
  const holes={},nonordinary={},hs=V.map(()=>[]),pair=V.map(()=>V.map(()=>[])),triples=[];
  for(let i of V)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
    let a=[i,j,k],m=(1<<i)|(1<<j)|(1<<k),f=or([and(arc[i][j],arc[i][k]),and(arc[j][i],arc[j][k]),and(arc[k][i],arc[k][j])]);
    let h=f===1?-1:fresh();
    if(extra.pinHoles)add(extra.pinHoles.includes(m)?h:-h);
    add(-h,-f);holes[m]=h;nonordinary[m]=or([h,f]);triples.push(m);
    for(const u of a)hs[u].push(h);
    for(const [u,w]of [[i,j],[j,k],[i,k]])pair[u][w].push(h);
  }
  for(let i of V)exact(hs[i],v[i].h);
  for(let i of V)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){
    let a=[i,j,k,l],m=a.reduce((v,i)=>v|(1<<i),0);add(...a.map(i=>nonordinary[m^(1<<i)]));
  }
  if(data.shell){
    const vars=[];for(let j of V)for(let t=0;t<4;t++)vars.push(arc[11+t][j]);
    const memo=new Map();
    function sel(k,words){
      if(!words.length)return -1;if(k===60)return 1;
      const b=vars[k],i=k>>2,bit=1<<(k&3),z=sel(k+1,words.filter(m=>!(m[i]&bit))),o=sel(k+1,words.filter(m=>m[i]&bit));
      if(z===o)return z;const key=k+','+z+','+o;if(memo.has(key))return memo.get(key);
      const f=or([and(-b,z),and(b,o)]);memo.set(key,f);return f;
    } add(sel(0,data.shell));
  }
  const selectors=V.map(()=>V.map(()=>[]));
  if(data.fullTables)for(let i of V)for(let j=i+1;j<n;j++){
    const opts=data.fullTables[i][j],clim=1+Math.max(0,...opts.map(v=>v[2])),hlim=1+Math.max(0,...opts.map(v=>v[4]));
    const cm5=un(V.slice(1,11).map(k=>and(arc[k][i],arc[k][j])),clim),cm6=un(V.slice(11).map(k=>and(arc[k][i],arc[k][j]))),holes=un(pair[i][j],hlim),choices=[];
    for(let [ab,ba,c5,c6,h] of data.fullTables[i][j]){
      const f=[ab?arc[i][j]:-arc[i][j],ba?arc[j][i]:-arc[j][i],...test(cm5,c5),...test(cm6,c6),...test(holes,h)];
      let selector=f.includes(-1)?-1:f.reduce(and,1);selectors[i][j].push(selector);if(selector!==-1)choices.push(selector);
    } add(...choices);
  }
  if(data.affine){
    // For a triple of deleted vertices use inherited order-twelve linear bounds.
    // B is the full objective minus the objective degrees at the three vertices.
    // The restricted value is B + sum(pair weights) - weight(the deleted triple).
    const Efull=v.reduce((s,x)=>s+x.p,0)/3,Hfull=v.reduce((s,x)=>s+x.h,0)/3,Ffull=Efull-Hfull;
    const P=V.map(()=>V.map(()=>null)),planes=[[1,0,136],[1,1,124],[1,2,120],[3,4,366]];
    for(let i of V)for(let j=i+1;j<n;j++){
      const qs=data.fullTables[i][j].map(([ab,ba,m5,m6,h])=>[13-(v[i].d-1)*ab-(v[j].d-1)*ba-v[i].inc[0]*v[j].inc[0]-m5-m6-h,h]);
      const s=selectors[i][j],parts=planes.map(([a,b])=>{
        const w=qs.map(([c,h])=>a*c-b*h),keys=[...new Set(w.filter((_,k)=>s[k]!==-1))].sort((x,y)=>x-y);
        return keys.map(k=>[k,or(s.filter((_,j)=>w[j]>=k))]);
      });
      const e=Efull-v[i].p-v[j].p,base=Ffull-v[i].p+v[i].h-v[j].p+v[j].h;
      const at=(test)=>or(s.filter((_,k)=>test(qs[k][0],qs[k][1])));
      const top=at((c,h)=>base+c-h===159),small=at((c,h)=>base+c-h===159&&e+c===169);
      P[i][j]={parts,top,small};
    }
    function impose(lists,R,guard,conclusion){
      if(guard===-1||conclusion===1)return;
      const [a,b,c]=lists;
      for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){
        const first=c.findIndex(x=>a[i][0]+b[j][0]+x[0]>R);if(first<0)continue;const z=c[first];
        if(i&&a[i-1][0]+b[j][0]+z[0]>R||j&&a[i][0]+b[j-1][0]+z[0]>R)continue;
        add(-guard,-a[i][1],-b[j][1],-z[1],conclusion);
      }
    }
    for(let i of V)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
      const m=(1<<i)|(1<<j)|(1<<k),tri=[P[i][j],P[i][k],P[j][k]],top=or(tri.map(x=>x.top)),small=or(tri.map(x=>x.small));
      function plane(t,cap,guard){
        const [a,b]=planes[t],R=cap-a*Efull+b*Hfull+[i,j,k].reduce((s,x)=>s+a*v[x].p-b*v[x].h,0),ls=tri.map(q=>q.parts[t]);
        impose(ls,R+a,guard,-1);impose(ls,R,guard,-nonordinary[m]);
        if(b)impose(ls,R-b,guard,-holes[m]);
      }
      planes.forEach((p,t)=>plane(t,p[2],1));
      plane(1,123,top);plane(0,133,top);plane(0,132,small);
    }
  }
  if(data.star)for(let i=1;i<n;i++)for(let j=i+1;j<n;j++){
    const first=selectors[0][i],second=selectors[0][j],third=selectors[i][j],m=1|(1<<i)|(1<<j);
    for(let a=0;a<first.length;a++)for(let b=0;b<second.length;b++){
      if(first[a]===-1||second[b]===-1)continue;
      const allowed=data.star[i][j][a][b],sets=[[],[]];
      for(let c=0;c<third.length;c++)if(third[c]!==-1){if(allowed[c]&2)sets[1].push(third[c]);if(allowed[c]&~2)sets[0].push(third[c]);}
      add(-first[a],-second[b],holes[m],...sets[0]);add(-first[a],-second[b],-holes[m],...sets[1]);
    }
  }
  if(tables)for(let i of V)for(let j=i+1;j<n;j++){
    let opts=tables[i][j],cm=un(V.slice(1,11).map(k=>and(arc[k][i],arc[k][j]))),h=un(pair[i][j],1+Math.max(0,...opts.map(x=>x[3]))),cover=[];
    for(let [back,ab,c,k] of opts){
      const factor=[ab?arc[i][j]:-arc[i][j],...(j>=1&&j<=10?[back?arc[j][i]:-arc[j][i]]:[]),...test(cm,c),...test(h,k)];
      if(factor.includes(-1))continue;
      cover.push(factor.reduce(and,1));
    }
    add(...cover);
  }
  return {variables,clauses,arc,holes};
}
function inspect(data,rows,holes){
  const V=Array.from({length:15},(_,i)=>i),H=new Set(holes),O=new Set(),F=new Set(),p=V.map(()=>0),h=V.map(()=>0),deg=rows.map(r=>r.filter(Boolean).length);
  for(const i of V){
    if(rows[i][i]||V.some(j=>rows[i][j]&&rows[j][i]))throw Error('loop/opposite');
    const inc=[0,0,0];for(const j of V)if(rows[j][i])inc[deg[j]-4]++;
    if(deg[i]!==data.v[i].d||inc.join()!==data.v[i].inc.join())throw Error('degree signature');
    if(data.M&&V.slice(11).reduce((m,j)=>m+(rows[j][i]?(1<<(j-11)):0),0)!==data.M[i])throw Error('marked row');
  }
  for(const i of V)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++){
    const T=[i,j,k],m=T.reduce((a,t)=>a|(1<<t),0);
    const fork=T.some(t=>T.every(y=>y===t||rows[t][y]));
    if(fork&&H.has(m))throw Error('fork hole');
    if(fork){F.add(m);continue;}if(H.has(m)){for(let t of T)h[t]++;}else{O.add(m);for(let t of T)p[t]++;}
  }
  if(H.size+O.size+F.size!==455||V.some(i=>h[i]!==data.v[i].h||p[i]!==data.v[i].p))throw Error('ordinary/hole degree');
  for(const i of V)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++)for(let l=k+1;l<15;l++){
    let T=[i,j,k,l],m=T.reduce((a,t)=>a|(1<<t),0);if(T.every(t=>O.has(m^(1<<t))))throw Error('ordinary K4');
  }
  return {E:O.size,A:deg.reduce((a,b)=>a+b),H:H.size,F:O.size-H.size};
}
module.exports={encode,inspect};
