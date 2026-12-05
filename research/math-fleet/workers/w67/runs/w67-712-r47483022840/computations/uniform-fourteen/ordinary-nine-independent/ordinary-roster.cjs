'use strict';

const choose2 = n => n*(n-1)/2;
const choose3 = n => n*(n-1)*(n-2)/6;
const first = mask => 31-Math.clz32(mask&-mask);
const pop = new Uint8Array(1<<14);
for(let mask=1;mask<pop.length;mask++) pop[mask]=1+pop[mask&(mask-1)];
const shapeCache=new Map();

function shape(n,e,degrees,hmin) {
  const sorted=degrees.slice().sort((a,b)=>b-a);
  const key=n+'/'+e+'/'+hmin+'/'+sorted.join(',');
  if(shapeCache.has(key)) return shapeCache.get(key);
  const k=14-n, arcs=sorted.reduce((a,b)=>a+b,0);
  const forks=sorted.reduce((a,d)=>a+choose2(d),0);
  const missed=choose3(n)-e-forks,extra=70-arcs;
  let ok=missed>=0&&missed<=6&&extra>=0&&extra<=k*n+choose2(k);
  if(ok) {
    const increments=[];
    for(const d of sorted)for(let t=0;t<k;t++)increments.push(d+t);
    for(let v=0;v<k;v++)for(let t=0;t<13;t++)increments.push(t);
    increments.sort((a,b)=>a-b);
    const lower=forks+increments.slice(0,extra).reduce((a,b)=>a+b,0);
    ok=lower<=146-Math.max(hmin,missed);
  }
  shapeCache.set(key,ok);return ok;
}

function family(n,word) {
  if(word.length!==choose3(n)||!/^[01]+$/.test(word))throw Error('bad lexical word');
  const full=(1<<n)-1,edges=[],degree=Array(n).fill(0),pairs=[],ix=Array.from({length:n},()=>new Int16Array(n));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){ix[i][j]=ix[j][i]=pairs.length;pairs.push([i,j]);}
  const links=Array.from({length:n},()=>new Uint16Array(n));
  for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1'){
    degree[a]++;degree[b]++;degree[c]++;
    for(const [x,y,z]of[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])links[x][y]|=1<<z;
    edges.push({a,b,c,mask:(1<<a)|(1<<b)|(1<<c),pairs:[ix[a][b],ix[a][c],ix[b][c]]});
  }
  return {n,word,full,edges,degree,pairs,ix,links,e:edges.length};
}

function audit(T,rows) {
  if(rows.length!==T.n||rows.some((s,i)=>s<0||s>T.full||(s>>i&1)))throw Error('bad arcs');
  for(let i=0;i<T.n;i++)for(let j=i+1;j<T.n;j++) {
    if((rows[i]>>j&1)&&(rows[j]>>i&1))throw Error('opposite arcs');
    let K=T.links[i][j]&~((1<<(j+1))-1);
    for(let s=K;s;s&=s-1){let k=first(s);if(T.links[i][k]&T.links[j][k]&K)throw Error('ordinary tetrahedron');}
  }
  for(const {a,b,c}of T.edges)if(((rows[a]>>b&1)&&(rows[a]>>c&1))||((rows[b]>>a&1)&&(rows[b]>>c&1))||((rows[c]>>a&1)&&(rows[c]>>b&1)))throw Error('ordinary fork');
}

function automorphisms(T) {
  const n=T.n,assign=Array(n).fill(-1),order=[],group=[];
  function visit(used){
    if(order.length===n) {
      const pi=assign.slice(),inv=Array(n),code=new Uint16Array(1<<n);
      for(let i=0;i<n;i++)inv[pi[i]]=i;
      for(let s=1;s<code.length;s++)code[s]=code[s&(s-1)]|(1<<pi[first(s)]);
      group.push({pi,inv,code,originalMask:T.full});return;
    }
    let k=-1,dom=0,best=Infinity;
    for(let u=0;u<n;u++)if(assign[u]<0){
      let d=0;outer:for(let v=0;v<n;v++){
        if((used>>v&1)||T.degree[u]!==T.degree[v])continue;
        for(let i=0;i<order.length;i++){const a=order[i];
          if(pop[T.links[u][a]]!==pop[T.links[v][assign[a]]])continue outer;
          for(let j=0;j<i;j++){const b=order[j];if((T.links[u][a]>>b&1)!==(T.links[v][assign[a]]>>assign[b]&1))continue outer;}
        }d|=1<<v;
      }
      if(!d)return;if(pop[d]<best){k=u;dom=d;best=pop[d];}
    }
    order.push(k);for(let s=dom;s;s&=s-1){const v=first(s);assign[k]=v;visit(used|(1<<v));}assign[k]=-1;order.pop();
  }visit(0);return group;
}

function canonicalRows(rows,group) {
  const stab=[];
  for(const g of group){let cmp=0;for(let i=0;i<rows.length&&!cmp;i++)cmp=g.code[rows[g.inv[i]]]-rows[i];if(cmp<0)return null;if(!cmp)stab.push(g);}
  return stab;
}

function rowAssignments(T,hmin,handle) {
  const {n,full,links}=T,choices=links.map((r,i)=>{
    const ind=new Uint8Array(full+1);ind[0]=1;const opts=[];
    for(let s=0;s<=full;s++){if(s){const j=first(s),t=s&(s-1);ind[s]=!(s>>i&1)&&!(r[j]&t)&&ind[t];}if(ind[s])opts.push(s);}
    return opts.sort((a,b)=>pop[b]-pop[a]||a-b);
  });
  const caps=choices.map(x=>pop[x[0]]).sort((a,b)=>b-a),profiles=[],prefix=[];
  function make(i,last,sum) {
    if(i===n){if(shape(n,T.e,prefix,hmin))profiles.push(prefix.slice());return;}
    const high=Math.min(caps[i],last),k=14-n;
    if(sum>choose2(n)||sum+high*(n-i)<70-k*n-choose2(k))return;
    for(let d=high;d>=0;d--){prefix.push(d);make(i+1,d,sum+d);prefix.pop();}
  }make(0,8,0);
  const ds=Array.from({length:n},(_,i)=>full^(1<<i)),memo=Array.from({length:n},()=>new Map()),out=Array(n).fill(0);
  function opts(i){if(!memo[i].has(ds[i]))memo[i].set(ds[i],choices[i].filter(s=>!(s&~ds[i])));return memo[i].get(ds[i]);}
  let nodes=0,raw=0;
  function visit(rem,ps){
    nodes++;
    if(!rem){raw++;handle(out);return;}
    const indices=[];for(let s=rem;s;s&=s-1)indices.push(first(s));
    const max=indices.map(i=>pop[opts(i)[0]]).sort((a,b)=>b-a);
    const pass=ps.filter(p=>p.every((v,i)=>v<=max[i]));if(!pass.length)return;
    let chosen=-1,short=null,next=null;
    for(const i of indices){
      const other=indices.filter(j=>j!==i).map(j=>pop[opts(j)[0]]).sort((a,b)=>b-a),bySize=new Map();
      for(const p of pass)for(let j=0;j<p.length;j++){
        if(j&&p[j]===p[j-1])continue;
        const q=p.slice(),v=q.splice(j,1)[0];if(!q.every((x,k)=>x<=other[k]))continue;
        if(!bySize.has(v))bySize.set(v,[]);bySize.get(v).push(q);
      }
      const list=opts(i).filter(s=>bySize.has(pop[s]));if(!list.length)return;
      if(!short||list.length<short.length){chosen=i;short=list;next=bySize;}
    }
    const bit=1<<chosen,left=rem^bit;
    for(const r of short){
      out[chosen]=r;let changed=0;
      for(let s=r&left;s;s&=s-1){const j=first(s);if(ds[j]&bit){ds[j]^=bit;changed|=1<<j;}}
      visit(left,next.get(pop[r]));for(let s=changed;s;s&=s-1)ds[first(s)]|=bit;
    }
  }visit(full,profiles);return {nodes,raw};
}
function invariant(T){
 const ds=T.degree,L=T.links;
 const vk=ds.map((d,i)=>d+':'+ds.flatMap((v,j)=>i===j?[]:[v*16+pop[L[i][j]]]).sort((a,b)=>a-b).join(','));
 return vk.sort().join(';');
}
function iso(T,U){
 if(T.n!==U.n||T.e!==U.e)return false;const n=T.n,a=Array(n).fill(-1),used=[];
 function rec(mask){
  if(mask===T.full)return true;
  let best=0,i0=-1;
  for(let i=0;i<n;i++)if(a[i]<0){
   let c=0;
   outer:for(let j=0;j<n;j++){
    if((mask>>j&1)||T.degree[i]!==U.degree[j])continue;
    for(let p=0;p<used.length;p++){
     const x=used[p];
     if(pop[T.links[i][x]]!==pop[U.links[j][a[x]]])continue outer;
     for(let q=0;q<p;q++){const y=used[q];if((T.links[i][x]>>y&1)!==(U.links[j][a[x]]>>a[y]&1))continue outer;}
    }c|=1<<j;
   }
   if(!c)return false;
   if(i0<0||pop[c]<pop[best]){i0=i;best=c;}
  }
  used.push(i0);
  for(let s=best;s;s&=s-1){const j=first(s);a[i0]=j;if(rec(mask|1<<j))return true;}
  a[i0]=-1;used.pop();return false;
 }return rec(0);
}
function root5(){
  const w=[];
  for(let m=0;m<1<<10;m++)if(pop[m]>=7){const str=Array.from({length:10},(_,i)=>String(m>>i&1)).join(''),T=family(5,str);
    try{audit(T,Array(5).fill(0));}catch{continue;}if(T.e>7)throw Error('unexpected ordinary five extremum');if(!w.some(B=>iso(T,B)))w.push(T);}
  return w;
}
function ordinaryChildren(T,e,handle){
 const L=e-T.e,n=T.n,m=T.pairs.length,omit=m-L;
 const slack=T.degree.map(x=>x+n-1-L),clauses=T.edges.map(E=>E.pairs.reduce((s,i)=>s|1<<i,0));
 if(omit<0||omit>m||slack.some(c=>c<0))return {nodes:0,children:0};
 const avail=(1<<m)-1,incident=Array(n).fill(0);T.pairs.forEach(([i,j],k)=>{incident[i]|=1<<k;incident[j]|=1<<k;});
 let nodes=0,children=0;
 function visit(missing,free,remaining){
  nodes++;
  if(!remaining){
    if(clauses.some(c=>!(c&missing)))return;
    let w='',p=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const l=n-j-1;w+=T.word.slice(p,p+l)+((missing>>T.ix[i][j]&1)?'0':'1');p+=l;
    }children++;handle(w);return;
  }
  for(let i=0;i<n;i++)if(!slack[i])free&=~incident[i];
  const size=s=>{let a=0;for(;s;s&=s-1)a++;return a;};
  if(size(free)<remaining)return;
  let selected=0,len=99,pack=0,covered=0;
  for(const c of clauses)if(!(c&missing)){
   const options=c&free;if(!options)return;
   const l=size(options);if(l<len){len=l;selected=options;}
   if(!(covered&options)){covered|=options;if(++pack>remaining)return;}
  }
  if(!selected)selected=free;
  for(let s=selected;s;s&=s-1){
    const bit=s&-s,pair=first(bit),[a,b]=T.pairs[pair];slack[a]--;slack[b]--;free&=~bit;
    visit(missing|bit,free,remaining-1);
    slack[a]++;slack[b]++;
  }
 }visit(0,avail,omit);return {nodes,children};
}
function ordinaryLevel(data,n,start=0,end=Infinity){
 const high={5:7,6:14,7:24,8:36,9:54},low={5:7,6:13,7:22,8:35,9:52};
 function list(j){
   if(j===5)return root5();
   const v=[];for(let e=low[j];e<=high[j];e++)for(const w of data['s'+j+'e'+e]||[])v.push(family(j,w));return v;
 }
 const old=list(n-1),roster=list(n),index=new Map();
 for(let i=0;i<roster.length;i++){const T=roster[i],key=invariant(T);if(!index.has(key))index.set(key,[]);if(index.get(key).some(j=>iso(T,roster[j])))throw Error('duplicate roster class '+n+'/'+i);index.get(key).push(i);}
 let calls=0,children=0;const used=new Set();
 for(let i=start;i<Math.min(end,old.length);i++)for(let e=low[n];e<=high[n];e++){
   const v=ordinaryChildren(old[i],e,w=>{
     const T=family(n,w),match=(index.get(invariant(T))||[]).find(j=>iso(T,roster[j]));
     if(match===undefined)throw Error('missing representative: '+w);
     used.add(match);
   });calls+=v.nodes;children+=v.children;
 }
 return {n,start,end:Math.min(end,old.length),parents:old.length,roster:roster.length,calls,children,seen:[...used].sort((a,b)=>a-b)};
}
const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');
const source=fs.readFileSync(process.argv[2]||'order6-10.json.gz');
if(crypto.createHash('sha1').update('blob '+source.length+'\0').update(source).digest('hex')!=='0f023882d31b9148bb1073935d41a60d058d8b51')throw Error('wrong input');
const data=JSON.parse(zlib.gunzipSync(source));for(let n=6;n<=9;n++){
 const r=ordinaryLevel(data,n);if(r.seen.length!==r.roster)throw Error('unused class');
 console.log(JSON.stringify(r));
}
