import assert from 'node:assert/strict';

function tableFor(drop) {
  let table = '';
  for (let i=0;i<15;i++) for (let j=i+1;j<15;j++) for (let k=j+1;k<15;k++) {
    const triple = [i,j,k].join(',');
    const positive = drop === 'positive5'
      ? !(k <= 4 || ['6,8,9','7,8,9'].includes(triple))
      : k <= 3 || ['6,7,8','6,7,9'].includes(triple);
    table += positive ? '1' : '0';
  }
  return table;
}

function inspectRelaxed(table,drop) {
 const n=15;
 function* subsets(k,start=0,prefix=[]){if(!k){yield prefix;return}for(let i=start;i<=n-k;i++)yield* subsets(k-1,i+1,[...prefix,i])}
 const signs=new Map(),sub={},key=(x,y)=>16*x+y,last=x=>key(x.at(-2),x.at(-1));let i=0;
 for(const t of subsets(3)){const v=table[i++];if(v!=='1'&&v!=='0')throw Error('Invalid sign');signs.set(t.join(','),v==='1')}
 if(i!==table.length)throw Error('Unexpected length');
 const o=(a,b,c)=>signs.get([a,b,c].join(',')),col=(t,s)=>t.slice(0,-2).every((x,j)=>o(x,t[j+1],t[j+2])===s);
 if(!o(6,7,8)||!o(6,7,9)||o(6,8,9)||o(7,8,9))throw Error('Wrong central packet');
 for(const [a,b,c,d] of subsets(4)){const g=[o(a,b,c),o(a,b,d),o(a,c,d),o(b,c,d)];if(g.slice(1).filter((x,j)=>x!==g[j]).length>1)throw Error('Bad packet')}
 for(let k=2;k<=6;k++)for(const b of [0,1])sub[k+','+b]=[...subsets(k)].filter(t=>col(t,!!b));
 if((drop!=='positive5'&&sub['5,1'].length)||(drop!=='negative6'&&sub['6,0'].length)||!sub['5,0'].length)throw Error('Chain lengths');
 for(const [k,l] of [[4,4],[3,5]]){const ep=new Set(sub[k+',1'].map(t=>key(t[0],t.at(-1))));if(sub[l+',0'].some(q=>ep.has(key(q[0],q.at(-1)))))throw Error('Mixed common endpoints')}
 const seeds=new Map(sub['5,0'].map(t=>[last(t),t])),goals=new Map(sub['4,1'].map(t=>[last(t),t])),edges={1:new Map,2:new Map,3:new Map};
 for(const family of [2,3]){
   const F=edges[family],pos=family===2?sub['3,1']:sub['2,1'],neg=family===2?sub['3,0']:sub['4,0'];
   for(const p of pos)for(const q of neg)if(p[0]===q[0]){const src=last(p),dst=last(q);if(!F.has(src))F.set(src,[]);F.get(src).push({next:dst,p,q})}
 }
 for(const [a,b,c] of subsets(3)){
   const t=[a,b,c],ab=key(a,b),ac=key(a,c),bc=key(b,c),positive=o(a,b,c);
   for(const [from,to] of (positive?[[bc,ac],[ac,ab]]:[[ab,ac],[ac,bc]])){
     if(!edges[1].has(from))edges[1].set(from,[]);
     edges[1].get(from).push({next:to,p:t,q:t,positive});
   }
 }
 const hits={};
 for(const w of ['','1','2','3','11','12','13','21','22','23','31','32','33']){
   let set=new Map([...seeds].map(([s,t])=>[s,{seed:t,steps:[]}]));
   for(const f of w){const next=new Map;for(const [p,path] of set)for(const e of edges[f].get(p)??[])if(!next.has(e.next))next.set(e.next,{seed:path.seed,steps:[...path.steps,{family:+f,positive:e.p,negative:e.q}]});set=next}
   hits[w]=null;for(const [v,p]of set)if(goals.has(v)){hits[w]={...p,destination:goals.get(v)};break}
 }
 return {positive4:sub['4,1'].length,negative5:sub['5,0'].length,positive5:sub['5,1'].length,negative6:sub['6,0'].length,hits};
}

function targetCounts(table) {
  const pair=[], triangle=[], ids=new Map(), sign=new Map();
  for(let b=0;b<15;b++)for(let c=b+1;c<15;c++){ids.set(16*b+c,pair.length);pair.push([b,c])}
  for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++){
    const good=table[triangle.length]==='1';triangle.push([a,b,c,good]);sign.set(256*a+16*b+c,good)
  }
  const pairId=(b,c)=>ids.get(16*b+c),bit=i=>1n<<BigInt(i);
  const positive3=Array(15).fill(0n),negative3=Array(15).fill(0n),negative4=Array(15).fill(0n);
  const rel=[[],...Array.from({length:3},()=>Array(105).fill(0n))];
  for(const [a,b,c,pos] of triangle){const A=pairId(a,b),B=pairId(a,c),C=pairId(b,c);
    if(pos){positive3[a]|=bit(C);rel[1][C]|=bit(B);rel[1][B]|=bit(A)}
    else{negative3[a]|=bit(C);rel[1][A]|=bit(B);rel[1][B]|=bit(C)}
  }
  let src=0n,dst=0n;
  for(const [a,b,c,s] of triangle)for(let d=c+1;d<15;d++){
    if(sign.get(256*b+16*c+d)!==s)continue;
    const D=pairId(c,d);
    if(s){dst|=bit(D);continue}
    negative4[a]|=bit(D);
    for(let e=d+1;e<15;e++)if(!sign.get(256*c+16*d+e))src|=bit(pairId(d,e));
  }
  for(let i=0;i<105;i++){
    const [b]=pair[i];rel[3][i]=negative4[b];
    for(let a=0;a<b;a++)if(positive3[a]&bit(i))rel[2][i]|=negative3[a];
  }
  function act(S,r){let T=0n;for(let i=0;i<105;i++)if(S&bit(i))T|=rel[r][i];return T}
  const hits=[];
  if(src&dst)hits.push('');
  for(let f=1;f<=3;f++){
    const S=act(src,f);if(S&dst)hits.push(String(f));
    for(let g=1;g<=3;g++)if(act(S,g)&dst)hits.push(String(f)+g)
  }
  const endpoints={},total=(S)=>S.toString(2).replaceAll('0','').length;
  for(const group of [[2,3],[1,2,3]]){
    let seen=src;
    for(let step=0;step<2;step++){let next=seen;for(const r of group)next|=act(seen,r);seen=next}
    const reached=seen&dst;
    endpoints[group.join('')]={count:total(reached),pairs:pair.filter((_,i)=>reached&bit(i))};
  }
  const matches=[];
  for(let i=0;i<105;i++)if(src&bit(i)){
    let seen=bit(i),stage=0,last=0n,dist=new Map;
    while(seen!==last){for(let j=0;j<105;j++)if((seen&dst&bit(j))&&!dist.has(j))dist.set(j,stage);last=seen;for(const f of [1,2,3])seen|=act(last,f);stage++}
    for(const [j,d] of dist)matches.push([pair[i],pair[j],d]);
  }
  return {seeds:total(src),goals:total(dst),endpoints,matches};

}

for (const {drop,table,positive4,negative5,positive5,negative6,seeds,goals} of [
  {
    "drop": "positive5",
    "table": "00011111111110011111111110111111111111111111111111111111111111111111111111111111111111111110011111111110111111111111111111111111111111111111111111111111111111111111111110111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111101111111111111111111111111111111111111111111111111111111",
    "positive4": 1237,
    "negative5": 1,
    "positive5": 2381,
    "negative6": 0,
    "seeds": 1,
    "goals": 45
  },
  {
    "drop": "negative6",
    "table": "11000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000",
    "positive4": 1,
    "negative5": 2651,
    "positive5": 0,
    "negative6": 3913,
    "seeds": 45,
    "goals": 1
  }
]) {
  assert.equal(tableFor(drop), table);
  const {hits,...counts}=inspectRelaxed(table,drop);
  assert.deepEqual(counts,{positive4,negative5,positive5,negative6});
  assert.ok(Object.values(hits).every(x=>x===null));
  const result=targetCounts(table);
  assert.equal(result.seeds,seeds);
  assert.equal(result.goals,goals);
  assert.deepEqual(result.matches,[]);
  console.log(drop,counts,{seeds,goals,matches:result.matches.length});
}
