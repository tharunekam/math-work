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
  // The final dispersion is 2(6-h); h≥4 forces every outdegree into 4..6.
  // Match each old row to a distinct permitted final row. Sorted intervals
  // [p_i,p_i+k] have ordered endpoints, so a monotone matching suffices.
  if(ok&&hmin>=4){
    ok=false;
    for(let q=0;q<=6-Math.max(hmin,missed)&&!ok;q++){
      const final=Array(q).fill(6).concat(Array(14-2*q).fill(5),Array(q).fill(4));
      let z=0;
      for(const p of sorted){
        while(z<final.length&&final[z]>p+k)z++;
        if(z===final.length||final[z]<p){z=99;break;}
        z++;
      }
      ok=z<=final.length;
    }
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

function scanNew(T,arcs,nextE,hmin,requireMax,handle,stats) {
  const {n,full,edges,pairs,ix,degree}=T,L=nextE-T.e, ds=arcs.map(s=>pop[s]),inc=Array(n).fill(0);
  for(let i=0;i<n;i++)for(let s=arcs[i];s;s&=s-1)inc[first(s)]|=1<<i;
  const oldMiss=choose3(n)-T.e-ds.reduce((a,v)=>a+choose2(v),0);
  const room=degree.map(d=>requireMax?n-1-L+d:2*n);
  const possible=room.reduce((s,v,i)=>s|((ds[i]<=v?1:0)<<i),0);
  const sources=edges.map(e=>[e.a,e.b,e.c].reduce((s,i)=>s|((arcs[i]&e.mask?1:0)<<i),0));
  const cost=new Uint16Array(full+1);
  for(let i=1;i<=full;i++)cost[i]=cost[i&(i-1)]+ds[first(i)];
  // I points to the new vertex; the new vertex points to O.
  for(let I=possible;;I=(I-1)&possible){
    const capacity=room.map((v,i)=>v-((I>>i&1)?ds[i]:0)-pop[I&inc[i]]);
    if(capacity.every(v=>v>=0)){
      let unresolved;
      const d=ds.map((v,i)=>v+(I>>i&1));
      for(let m=0;m<=n-pop[I];m++){
        const t=choose2(n)-choose2(m)-cost[I]-L;
        if(t<0)break;
        if(t>6-oldMiss||!shape(n+1,nextE,d.concat(m),hmin))continue;
        let eligible=full^I;
        for(let i=0;i<n;i++)if(capacity[i]<m-1)eligible&=~(1<<i);
        if(pop[eligible]<m)continue;
        if(!unresolved)unresolved=edges.filter((_,i)=>!(sources[i]&I));
        for(let O=eligible;;O=(O-1)&eligible){
          if(pop[O]===m){
            stats.directions++;
            const needed=[];let valid=true,packed=0;
            const taken=new Uint8Array(pairs.length);
            for(const e of unresolved)if(pop[e.mask&O]<2) {
              if(!t){valid=false;break;}
              needed.push(e.pairs);
              if(e.pairs.every(j=>!taken[j])){for(const j of e.pairs)taken[j]=1;if(++packed>t){valid=false;break;}}
            }
            if(valid){
              const keep=pairs.map(([a,b])=>+!(
                ((I>>a&1)&&(arcs[a]>>b&1))||((I>>b&1)&&(arcs[b]>>a&1))||((O>>a&1)&&(O>>b&1))));
              const left=capacity.map((r,i)=>r-((O>>i&1)?m-1:0));
              const forcedKeep=new Uint8Array(pairs.length);
              function remove(j,value){
                const [a,b]=pairs[j];keep[j]-=value;left[a]-=value;left[b]-=value;
              }
              const canRemove=j=>keep[j]&&!forcedKeep[j]&&left[pairs[j][0]]>0&&left[pairs[j][1]]>0;
              function finish(j,k) {
                if(!k){stats.children++;handle(I,O,keep);return;}
                for(;j<pairs.length;j++)if(canRemove(j)){
                  remove(j,1);finish(j+1,k-1);remove(j,-1);
                }
              }
              function hit(k) {
                let best=null;
                for(const clause of needed)if(clause.every(j=>keep[j])){
                  const options=clause.filter(canRemove);
                  if(!k||!options.length)return;
                  if(!best||options.length<best.length)best=options;
                }
                if(!best){finish(0,k);return;}
                // Partition by the first omitted pair of the selected clause.
                for(const j of best){remove(j,1);hit(k-1);remove(j,-1);forcedKeep[j]=1;}
                for(const j of best)forcedKeep[j]=0;
              }
              hit(t);
            }
          }
          if(!O)break;
        }
      }
    }
    if(!I)break;
  }
}
function extend(T,arcs,I,O,keep) {
  let word='',k=0;
  for(let a=0;a<T.n;a++)for(let b=a+1;b<T.n;b++) {
    const m=T.n-1-b;word+=T.word.slice(k,k+m)+keep[T.ix[a][b]];k+=m;
  }
  return [family(T.n+1,word),arcs.map((v,i)=>v|((I>>i&1)<<T.n)).concat(O)];
}
function stepStabilizer(T,I,O,keep,group){
  const stab=[];
  for(const g of group){
    const rename=s=>(s&~g.originalMask)|g.code[s&g.originalMask];
    let cmp=rename(I)-I||rename(O)-O;
    for(let j=0;j<T.pairs.length&&!cmp;j++){
      const [a,b]=T.pairs[j],ia=g.inv[a]??a,ib=g.inv[b]??b;
      cmp=keep[T.ix[ia][ib]]-keep[j];
    }
    if(cmp<0)return null;if(!cmp)stab.push(g);
  }
  return stab;
}
function sparseOld(T){
  const n=T.n;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const e2=T.e-T.degree[i]-T.degree[j]+pop[T.links[i][j]];
    if((n-2===11&&e2>100)||(n-2===12&&e2>133))return false;
    if(n===14)for(let k=0;k<j;k++) {
      const e3=e2-T.degree[k]+pop[T.links[k][i]]+pop[T.links[k][j]]-(T.links[i][j]>>k&1);
      if(e3>100)return false;
    }
  }return true;
}
function auditRoot(T,{through=14,hmin=3,sym=true,validate=true,limit=12}={}) {
  const next={9:[73,74,75],10:[100],11:[133],12:[172],13:[218]};
  const group=sym?automorphisms(T):[];
  const levels={},witnesses=[];
  function visit(B,rows,stab){
    if(validate)audit(B,rows);
    const S=levels[B.n]??={bases:0,directions:0,children:0,terminal:0};
    S.bases++;
    if(B.n===through){
      S.terminal++;
      if(witnesses.length<limit)witnesses.push({n:B.n,e:B.e,word:B.word,rows:rows.slice()});
      return;
    }
    for(const e of next[B.n])scanNew(B,rows,e,hmin,true,(I,O,keep)=>{
      const g=sym?stepStabilizer(B,I,O,keep,stab):[];
      if(!g)return;
      const [C,rs]=extend(B,rows,I,O,keep);
      if(!sparseOld(C))return;
      visit(C,rs,g);
    },S);
  }
  const assignments=rowAssignments(T,hmin,rows=>{
    const stab=sym?canonicalRows(rows,group):[];
    if(stab)visit(T,rows,stab);
  });
  return {n:T.n,e:T.e,through,hmin,sym,rawAssignments:assignments.raw,assignmentNodes:assignments.nodes,
    groupOrder:sym?group.length:null,levels,witnesses};
}

function checkReference(T,rows,I,O,L,hmin){
  // Construct permitted pairs from explicit tetrahedra with repeated colours.
  // Diagonal repeated triples are absent. The only accepted triples are
  // ordinary triples and (i,i,j) if row i contains j.
  const n=T.n,rs=rows.map((v,i)=>v|((I>>i&1)<<n)).concat(O),C=n+1;
  function accepted(a,b,c,keep) {
    const [x,y,z]=[a,b,c].sort((s,t)=>s-t);
    if(x===z)return false;
    if(x===y)return !!(rs[x]>>z&1);
    if(y===z)return !!(rs[y]>>x&1);
    return z===n?keep[T.ix[x][y]]:!!(T.links[x][y]>>z&1);
  }
  function noK4(keep,onlyRepeated){
    for(let a=0;a<C;a++)for(let b=a;b<C;b++)for(let c=b;c<C;c++)for(let d=c;d<C;d++){
      if(onlyRepeated&&a!==b&&b!==c&&c!==d)continue;
      if(accepted(a,b,c,keep)&&accepted(a,b,d,keep)&&accepted(a,c,d,keep)&&accepted(b,c,d,keep))return false;
    }
    return true;
  }
  const keep=T.pairs.map(()=>0);
  const allowed=[];for(let j=0;j<keep.length;j++){keep[j]=1;if(noK4(keep,true))allowed.push(j);keep[j]=0;}
  if(allowed.length<L)return [];
  for(const j of allowed)keep[j]=1;
  const result=[];
  function visit(start,omit){
    if(!omit){
      const d=T.degree.slice();for(let j=0;j<keep.length;j++)if(keep[j]){const [a,b]=T.pairs[j];d[a]++;d[b]++;}
      if(d.every(x=>x>=L)&&noK4(keep,false)&&shape(C,T.e+L,rs.map(x=>pop[x]),hmin))result.push(keep.join(''));return;
    }
    for(let i=start;i<=allowed.length-omit;i++){keep[allowed[i]]=0;visit(i+1,omit-1);keep[allowed[i]]=1;}
  }visit(0,allowed.length-L);return result.sort();
}
function selfTest(words) {
 const T=family(9,words.s9e54[0]),rows=[134,88,162,289,12,273,37,88,194],stats={directions:0,children:0},out=new Map();
 scanNew(T,rows,73,3,true,(i,o,k)=>{const [G,s]=extend(T,rows,i,o,k);audit(G,s);const id=i+'/'+o;if(!out.has(id))out.set(id,[]);out.get(id).push(k.join(''));},stats);
 if(stats.children!==40)throw Error('historical surviving intermediate');
 let checks=0;
 for(const [I,O] of [[5,472],[5,376],[5,346],[68,313],[320,61],[465,38],[0,511],[511,0]]){
   const x=checkReference(T,rows,I,O,19,3),y=(out.get(I+'/'+O)||[]).sort();
   if(JSON.stringify(x)!==JSON.stringify(y))throw Error('incorrect projection '+I+'/'+O);checks++;
 }
 return {checks,eligibleDirections:stats.directions,children:stats.children};
}
if(require.main===module){
  const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');
  const opt=Object.fromEntries(process.argv.slice(2).map(x=>{
    const m=/^--([a-z]+)=(.*)$/.exec(x);if(!m)throw Error('expected --key=value');return [m[1],m[2]];
  }));
  const source=fs.readFileSync(opt.input||'order6-10.json.gz');
  const oid=crypto.createHash('sha1').update('blob '+source.length+'\0').update(source).digest('hex');
  if(oid!=='0f023882d31b9148bb1073935d41a60d058d8b51')throw Error('wrong canonical roster');
  const data=JSON.parse(zlib.gunzipSync(source)),order=+(opt.order||9),edge=+opt.edge;
  if(opt.selftest==='true'){console.log(JSON.stringify(selfTest(data)));return;}
  const through=+(opt.through||14),hmin=+(opt.hmin||4),sym=opt.sym!=='false';
  const roster=data['s'+order+'e'+edge];if(!roster||![9,10].includes(order)||![3,4].includes(hmin)||!Number.isInteger(through)||through<order||through>14)throw Error('unsupported scope');
  const start=+(opt.start||0),end=+(opt.end||roster.length);
  if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end>roster.length||end<start)throw Error('bad interval');
  for(let id=start;id<end;id++){
    const t=performance.now(),B=family(order,roster[id]);if(B.e!==edge)throw Error('roster edge count');
    const result=auditRoot(B,{through,hmin,sym});
    console.log(JSON.stringify({status:'COMPLETE',oid,id,rosterLength:roster.length,
      inputWord:roster[id],seconds:Math.round(performance.now()-t)/1000,...result}));
  }
}
