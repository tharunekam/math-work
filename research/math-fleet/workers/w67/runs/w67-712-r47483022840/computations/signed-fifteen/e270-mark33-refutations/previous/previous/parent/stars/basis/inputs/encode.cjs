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
  function un(lits){
    const pos=lits.filter(x=>x===1).length;
    const xs=lits.filter(x=>Math.abs(x)!==1), n=xs.length;
    if(n<=1)return Array(pos).fill(1).concat(xs,Array(lits.length-pos-n).fill(-1));
    const l=un(xs.slice(0,n>>1)),r=un(xs.slice(n>>1)),o=Array.from({length:n},fresh);
    for(let i=0;i<=l.length;i++)for(let j=0;j<=r.length;j++){
      if(i+j)add(o[i+j-1],...(i?[-l[i-1]]:[]),...(j?[-r[j-1]]:[]));
      if(i+j<n)add(-o[i+j],...(i<l.length?[l[i]]:[]),...(j<r.length?[r[j]]:[]));
    }
    return Array(pos).fill(1).concat(o,Array(lits.length-pos-n).fill(-1));
  }
  function test(o,k){if(k<0||k>o.length)return [-1];return [...(k?[o[k-1]]:[]),...(k<o.length?[-o[k]]:[])];}
  const exact=(xs,k)=>{for(let l of test(un(xs),k))add(l);};
  const arc=V.map(i=>V.map(j=>i===j?-1:i===0?(v[j].inc[0]?1:-1):i>=11?(M[j]&(1<<(i-11))?1:-1):fresh()));
  for(let i of V)for(let j=i+1;j<n;j++)add(-arc[i][j],-arc[j][i]);
  for(let i of V){exact(arc[i],v[i].d);exact(V.slice(1,11).map(j=>arc[j][i]),v[i].inc[1]);}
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
  if(tables)for(let i of V)for(let j=i+1;j<n;j++){
    let opts=tables[i][j],cm=un(V.slice(1,11).map(k=>and(arc[k][i],arc[k][j]))),h=un(pair[i][j]),cover=[];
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
    if(V.slice(11).reduce((m,j)=>m+(rows[j][i]?(1<<(j-11)):0),0)!==data.M[i])throw Error('marked row');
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
