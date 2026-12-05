function triangleBoards(limit=12,maxv=9,control8=false){
 const pop=n=>{let count=0;while(n){n&=n-1;count++}return count}
 function canonical(adj){
   const n=adj.length;
   const alldeg=adj.map(pop),start=[];
   for(let d=0;d<=n;d++){const cell=[];for(let i=0;i<n;i++)if(alldeg[i]===d)cell.push(i);if(cell.length)start.push(cell)}
   let best=null;
   function branch(part){
     while(true){
       const masks=part.map(c=>c.reduce((u,x)=>u|(1<<x),0)),next=[];
       for(const c of part){
         if(c.length===1){next.push(c);continue}
         const groups=new Map();
         for(const v of c){
           const sig=String.fromCharCode(...masks.map(m=>48+pop(m&adj[v])));
           if(!groups.has(sig))groups.set(sig,[]);
           groups.get(sig).push(v)
         }
         for(const sig of [...groups.keys()].sort())next.push(groups.get(sig))
       }
       if(next.length===part.length)break;
       part=next;
     }
     let k=-1;
     for(let i=0;i<part.length;i++)if(part[i].length>1&&(k<0||part[i].length<part[k].length))k=i;
     if(k<0){
       const vs=part.map(c=>c[0]), out=[];
       for(let j=0;j<n;j++){let mask=0;for(let i=0;i<n;i++)if(adj[vs[j]]&(1<<vs[i]))mask|=1<<i;out.push(mask)}
       const key=String.fromCharCode(...out);if(best===null||key<best)best=key;return
     }
     const c=part[k],seen=[];
     for(const v of c){
       if(seen.some(w=>((adj[v]^adj[w])&~((1<<w)|(1<<v)))===0))continue;
       seen.push(v);
       branch([...part.slice(0,k),[v],c.filter(u=>u!==v),...part.slice(k+1)])
     }
   }
   branch(start);return best
 }
 let graphs=new Set([canonical([6,5,3])]),out={};
 for(let m=3;m<=limit;m++){
   if(m>=11||(control8&&m===8)){out[m]=Array.from(graphs).filter(k=>m===8?k.length===6:(k.length>=7&&k.length<=m-3)).map(k=>Array.from(k,c=>c.charCodeAt(0)))}
   if(m===limit)break;
   let next=new Set();
   for(const key of graphs){
     const g=Array.from(key,c=>c.charCodeAt(0)),n=g.length;
     for(let a=0;a<n;a++)for(let b=a+1;b<=n;b++){
       if((b===n&&n===maxv)||(g[a]&(1<<b)))continue;
       const h=g.slice();if(b===n)h.push(0);h[a]|=1<<b;h[b]|=1<<a;next.add(canonical(h))
     }
   }
   graphs=next;
 }
 return out
}

function edgePrimeScan(g,s,oddControl=false) {
 const n=g.length;
 const pc=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24};
 const E=[], T=[], W=[], eid=Array.from({length:n},()=>Array(n).fill(-1)), by=Array.from({length:s},()=>Array(s).fill(-1)), ng=Array(s).fill(0);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(g[i]&(1<<j)){
   eid[i][j]=eid[j][i]=E.length;E.push((1<<i)|(1<<j));
 }
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   const vec=[[eid[j][k],1],[eid[i][k],-1],[eid[i][j],1]].filter(e=>e[0]>=0);
   const obj={v:(1<<i)|(1<<j)|(1<<k),a:vec};
   if(vec.length===3)T.push(obj);
   else if(vec.length===2){let [[a],[b]]=vec;by[a][b]=by[b][a]=W.length;ng[a]|=1<<b;ng[b]|=1<<a;W.push(obj);}
 }
 const hist=Array(20).fill(0),bad=[],fullCount=T.length;
 let forestCount=0,completeNever=0;
 if(T.length<(oddControl?1:2))return {hist,bad,forestCount,completeNever};
 const choose=Array.from({length:14},()=>Array(14).fill(0));for(let i=0;i<14;i++){choose[i][0]=choose[i][i]=1;for(let j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j]}
 function det(a){
   let prev=1,sign=1;
   for(let i=0;i<a.length-1;i++){
     let p=i;while(p<a.length&&!a[p][i])p++;if(p===a.length)return 0;
     if(p!==i){[a[p],a[i]]=[a[i],a[p]];sign=-sign;}
     const v=a[i][i];for(let j=i+1;j<a.length;j++)for(let k=i+1;k<a.length;k++){
       const u=v*a[j][k]-a[j][i]*a[i][k];if(u%prev)throw Error('inexact');a[j][k]=u/prev;
     }prev=v;
   }return sign*a.at(-1).at(-1);
 }
 for(let t=oddControl?1:2;t<=Math.min(s-n,fullCount);t++){
   const tp=[],ed=Array(s).fill(0),extra=Array(s).fill(0);
   function analyze(selected){
     completeNever++;
     const comp=Array(s).fill(-1),orient=Array(s).fill(0),adj=Array.from({length:s},()=>[]);
     for(const w of selected){const [[a,p],[b,q]]=W[w].a;adj[a].push([b,-p*q]);adj[b].push([a,-p*q]);}
     let nc=0;
     for(let i=0;i<s;i++)if(comp[i]<0){
       const stack=[[i,-1]];comp[i]=nc;orient[i]=1;
       while(stack.length){let [j,pr]=stack.pop();for(const [k,sg] of adj[j]){
         if(k===pr)continue;if(comp[k]>=0)return;comp[k]=nc;orient[k]=orient[j]*sg;stack.push([k,j]);
       }}nc++;
     }
     if(nc!==t)throw Error('forest count');
     forestCount++;
     const a=Array.from({length:t},()=>Array(t).fill(0));
     tp.forEach((u,j)=>{for(const [e,sign] of T[u].a)a[comp[e]][j]+=orient[e]*sign});
     let d=Math.abs(det(a));if(d>16)throw Error('bound');hist[d]++;
     let p=d;if(p){while(p%2===0)p/=2;if(!oddControl)while(p%3===0)p/=3;}
     if(p>1 && bad.length<32)bad.push({edges:E.slice(),triangles:[...tp.map(u=>T[u].v),...selected.map(u=>W[u].v)],det:d});
   }
   function matching(need) {
     const selected=[];
     function rec(live){
       if(!live){analyze(selected);return;}
       let pick=-1,opts=0,best=Infinity;
       for(let b=live;b;b&=b-1){
         let j=31-Math.clz32(b&-b),mask=live&ng[j],required=need[j];
         if(required>pc(mask))return;
         let size=choose[pc(mask)][required];
         if(size<best){best=size;pick=j;opts=mask;}
       }
       const k=need[pick],rest=live^(1<<pick);
       function neighbors(mask,count){
         if(count===0){
           let rem=rest;
           for(let b=rest;b;b&=b-1){let i=31-Math.clz32(b&-b);if(need[i]===0)rem^=1<<i;}
           rec(rem);return;
         }
         if(pc(mask)<count)return;
         for(let q=mask;q;q&=q-1){
           const z=q&-q,i=31-Math.clz32(z);
           if(!need[i])continue;
           need[i]--;selected.push(by[pick][i]);
           neighbors(q^z,count-1);selected.pop();need[i]++;
         }
       }
       neighbors(opts,k);
     }
     let live=0;for(let i=0;i<s;i++)if(need[i])live|=1<<i;
     rec(live);
   }
   function distribute(start,left,hot,odd,high,max) {
     if(!left){
       if((oddControl?high===0:(high<2 && max<3))|| t+pc(odd)/2>s-n)return;
       const need=extra.map((d,i)=>2+d-ed[i]);
       if(need.some((d,i)=>d<0||d>pc(ng[i])))return;
       matching(need);return;
     }
     for(let i=start;i<s;i++){
       const h=hot|E[i];if(pc(h)>s-n)continue;
       const prior=extra[i];extra[i]++;
       distribute(i,left-1,h,odd^E[i],high+(prior===0),Math.max(max,prior+1));extra[i]--;
     }
   }
   function full(j,left){
     if(!left){distribute(0,t,0,0,0,0);return;}
     for(let i=j;i<=fullCount-left;i++){
       tp.push(i);for(const [r] of T[i].a)ed[r]++;
       full(i+1,left-1);
       for(const [r] of T[i].a)ed[r]--;tp.pop();
     }
   }
   full(0,t);
 }
 return {hist,bad,forestCount,completeNever}
}

function extensionAudit(record) {
 const edges=record.edges, base=record.triangles;
 const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
 function incidence(e,t){return (e&t)===e?(pop(e&((e^t)-1))%2?-1:1):0;}
 function det(m){
  const a=m.map(row=>row.map(BigInt));let sign=1n,prev=1n;
  for(let i=0;i<a.length-1;i++){
   let j=i;while(j<a.length&&!a[j][i])j++;if(j===a.length)return 0;
   if(i!==j){[a[i],a[j]]=[a[j],a[i]];sign=-sign;}
   const p=a[i][i];for(let j=i+1;j<a.length;j++)for(let l=i+1;l<a.length;l++){
    const z=p*a[j][l]-a[j][i]*a[i][l];if(z%prev)throw Error("nonexact division");
    a[j][l]=z/prev;
   }prev=p;
  }
  return Number(sign*a.at(-1).at(-1));
 }
 const cols=new Set();
 for(const a of edges)for(const b of edges){const x=a|b;if(pop(x)===3&&!base.includes(x))cols.add(x);}
 const gcd=(a,b)=>b?gcd(b,a%b):a, cases=[];
 for(const t of [...cols].sort((a,b)=>a-b)){
  const ts=[...base,t],mat=edges.map(e=>ts.map(t=>incidence(e,t)));
  const a=ts.map((_,j)=>Math.abs(det(mat.map(row=>row.filter((_,k)=>j!==k)))));
  const divisor=a.reduce(gcd,0);const indices=a.map(z=>z/divisor);
  cases.push({t,indices,zero:indices.includes(0),has_unit:indices.includes(1)});
 }return cases;
}
function main() {
  const boards=triangleBoards(12,9,true), cases={}, allExtensions=[];
  let control;
  for(const [s,v] of [[8,6],[11,7],[11,8],[12,7],[12,8],[12,9]]){
    let graphs=0, covers=0;
    const hist=Array(20).fill(0), exceptions=[];
    for(const board of boards[s]){
      if(board.length!==v)continue;
      graphs++;
      const r=edgePrimeScan(board,s,s===8);
      covers+=r.completeNever;
      r.hist.forEach((n,i)=>hist[i]+=n);
      exceptions.push(...r.bad);
    }
    const highCount=hist.reduce((total,count,d)=>{
      let p=d;
      if(p){while(p%2===0)p/=2;if(s!==8)while(p%3===0)p/=3;}
      return total+(p>1?count:0);
    },0);
    if(highCount!==exceptions.length) throw Error("exception list truncated");
    if(s===8){control={boards:graphs,h:hist,raw:covers,ex:exceptions};continue;}
    cases[s+"-"+v]={triangle_containing_boards:graphs,covers,
      forest_determinants:hist.slice(0,17),exceptions};
    for(const witness of exceptions) {
      if(s!==12 || witness.det!==5) throw Error("unexpected smaller-order obstruction");
      const lifts=extensionAudit(witness);
      if(lifts.some(x=>!x.has_unit))throw Error("unit-free extension");
      allExtensions.push(lifts);
    }
  }
  if(control.ex.length || allExtensions.length!==4 ||
     allExtensions.reduce((s,x)=>s+x.length,0)!==39)throw Error("incorrect coverage");
  console.log(JSON.stringify({order_eight_odd_control:control,cases,extension_indices:allExtensions},null,2));
}
if(require.main===module)main();
