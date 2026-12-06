'use strict';

function check(b,msg) { if(!b) throw Error(msg); }
function pop(x) { let n=0; for(;x;x&=x-1)n++; return n; }
function permutations(a) {
  return a.length ? a.flatMap((v,k)=>permutations(a.slice(0,k).concat(a.slice(k+1))).map(p=>[v,...p])) : [[]];
}

function finiteMoments() {
  let subsetLaws=0, centeredFormTests=0;
  for(let n=2;n<=7;n++) for(let d=0;d<=n;d++) for(let signs=0;signs<1<<n;signs++) {
    let m=0,s=0,s2=0;
    const sSum=2*pop(signs)-n;
    for(let active=0;active<1<<n;active++) if(pop(active)===d) {
      const u=2*pop(active&signs)-d;
      m++;s+=u;s2+=u*u;
    }
    check(n*s===m*d*sSum,'conditional mean');
    check((m*s2-s*s)*n*n*(n-1)===m*m*d*(n-d)*(n*n-sSum*sSum),'conditional variance');
    subsetLaws++;
  }
  for(let code=1;code<81;code++) for(let phases=0;phases<16;phases++) {
    let z=code;
    const w=Array.from({length:4},()=>{const x=z%3;z=Math.floor(z/3);return x;});
    const q=w.reduce((a,b)=>a+b,0),v=w.reduce((a,b)=>a+b*b,0);
    const signed=[];
    for(let bits=0;bits<16;bits++){
      let s=0;
      for(let i=0;i<4;i++){
        const negative=((phases>>i)^(bits>>(i>>1))^(bits>>(2+(i&1))))&1;
        s+=negative?-w[i]:w[i];
      }
      signed.push(s);
    }
    const sum=f=>signed.reduce((a,s)=>a+f(s),0);
    check(sum(s=>s*s)===16*v,'quadratic variance');
    check(sum(s=>s**4)<=16*9*v*v,'quadratic fourth moment');
    for(let b=0;b<=q;b++) {
      const a=sum(s=>Math.abs(s-(2*b-q)));
      check(a>=sum(Math.abs)&&9*a*a>=256*q,'absolute centered bound');
      centeredFormTests++;
    }
  }
  return {subsetLaws,centeredFormTests};
}

function cube(n) {
  const V=1<<n,axes=Array.from({length:n},(_,i)=>i);
  const even=[],odd=[];
  for(let x=0;x<V;x++)(pop(x)%2?odd:even).push(x);
  const edges=[],idx=Array.from({length:V},()=>[]);
  for(const x of even) for(const i of axes) {
    const y=x^(1<<i),id=edges.length;
    edges.push({i,x,y,a:even.indexOf(x),b:odd.indexOf(y),p:(pop(x)-((x>>i)&1))%2});
    idx[x][i]=id;idx[y][i]=id;
  }
  const faces=[];
  for(let x=0;x<V;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    if(!(x&((1<<i)|(1<<j))))faces.push([idx[x][i],idx[x^(1<<j)][i],idx[x][j],idx[x^(1<<i)][j]]);
  const maps=[];
  for(const p of permutations(axes))for(let t=0;t<V;t++) {
    const vertex=x=>p.reduce((z,j,i)=>z^(((x>>i)&1)<<j),t);
    maps.push(edges.map(e=>idx[vertex(e.x)][p[e.i]]));
  }
  return {n,V,edges,faces,maps,shore:even.length};
}

// Add dummy edges to make a regular bipartite multigraph. Each real copy of
// an edge is removed once by one of the successive perfect matchings.
function color(c,weight,k) {
  const m=c.shore;
  const A=Array.from({length:m},()=>Array(m).fill(0));
  const real=Array.from({length:m},()=>Array(m).fill(0));
  const ids=Array.from({length:m},()=>Array(m).fill(-1));
  c.edges.forEach((e,i)=>{A[e.a][e.b]=weight[i];real[e.a][e.b]=weight[i];ids[e.a][e.b]=i;});
  const dl=A.map(r=>k-r.reduce((a,b)=>a+b,0));
  const dr=Array.from({length:m},(_,b)=>k-A.reduce((s,r)=>s+r[b],0));
  check([...dl,...dr].every(z=>z>=0),'degree reserve');
  for(let a=0,b=0;a<m&&b<m;) {
    if(!dl[a]){a++;continue;}
    if(!dr[b]){b++;continue;}
    const t=Math.min(dl[a],dr[b]);A[a][b]+=t;dl[a]-=t;dr[b]-=t;
  }
  const out=[];
  for(let slot=0;slot<k;slot++){
    const owner=Array(m).fill(-1);
    function augment(a,seen) {
      for(let b=0;b<m;b++)if(A[a][b]>0&&!seen[b]){
        seen[b]=true;
        if(owner[b]===-1||augment(owner[b],seen)){owner[b]=a;return true;}
      }
      return false;
    }
    for(let a=0;a<m;a++)check(augment(a,Array(m).fill(false)),'perfect matching');
    const row=[];
    owner.forEach((a,b)=>{A[a][b]--;if(real[a][b]>0){real[a][b]--;row.push(ids[a][b]);}});
    out.push(row);
  }
  check(real.every(r=>r.every(z=>z===0)),'all copies colored');
  return out;
}

function packing() {
  const c=cube(3),q=32,k=q/2;
  let state=141523,inputs=0,ensembles=0,children=0,facesChecked=0,physicalLoads=0,nonzeroEdits=0;
  function randomId(m){state=(Math.imul(1664525,state)+1013904223)>>>0;return Math.floor(state/2**32*m);}
  for(let H=0;H<1<<c.edges.length;H++){
    if(pop(H)!==c.edges.length/2||c.faces.some(f=>f.every(e=>(H>>e)&1)))continue;
    inputs++;
    let done=false;
    for(let trial=0;trial<50&&!done;trial++){
      const loads=Array(c.edges.length).fill(0);
      for(let w=0;w<q;w++) {
        const map=c.maps[randomId(c.maps.length)];
        map.forEach((physical,e)=>{loads[physical]+=(H>>e)&1;});
      }
      if(Array.from({length:c.V},(_,x)=>c.edges.reduce((s,e,i)=>s+((e.x===x||e.y===x)?Math.abs(loads[i]-k):0),0)).some(z=>z>k))continue;
      const out=Array.from({length:q},(_,w)=>c.edges.map(e=>e.p^Number(w>=k)));
      for(let bank=0;bank<2;bank++)for(const add of [0,1]){
        const weights=c.edges.map((e,i)=>{
          const diff=loads[i]-k;
          return ((e.p^bank)!==add && (add?diff>0:diff<0))?Math.abs(diff):0;
        });
        const batches=color(c,weights,k);
        batches.forEach((batch,w)=>{
          const used=new Set();
          for(const id of batch){
            const e=c.edges[id];
            check(!used.has(e.x)&&!used.has(e.y),'matching in one child');
            used.add(e.x);used.add(e.y);out[bank*k+w][id]=add;nonzeroEdits++;
          }
        });
      }
      out.forEach(E=>{
        for(const f of c.faces){const v=f.reduce((s,e)=>s+E[e],0);check(v>0&&v<4,'covered child square');facesChecked++;}
        check(Math.abs(E.reduce((a,b)=>a+b,0)-c.edges.length/2)<=c.V/2,'individual density');
        children++;
      });
      loads.forEach((v,i)=>{check(out.reduce((s,E)=>s+E[i],0)===v,'exact physical exchange');physicalLoads++;});
      done=true;ensembles++;
    }
    check(done,'no reserve-feasible ensemble found');
  }
  return {dimension:c.n,copies:q,inputs,ensembles,children,facesChecked,physicalLoads,nonzeroEdits};
}


function positiveVacancyExample() {
  const n=9,m=8,h=1,vertices=1<<n,shift=3;
  function f(x,i){
    const bit=k=>(x>>k)&1;
    if(i===8)return pop(x&255)&1;
    if(bit(8)) {
      return (pop(x&((1<<i)-1))+(i===0?bit(7):i===7?bit(0):0))&1;
    }
    const a=bit(0)^bit(1),b=bit(2)^bit(3);
    if(i<4)return (i<2?b:a)^(i&1);
    return (a&b)^bit(1)^bit(3)^(pop(x&240)&1)^bit(i);
  }
  function child(x,i,w){
    if(((x>>8)&1)===0&&i>=4&&i<8)return (pop(x&~(1<<i))&1)^w;
    return f(x^(w?shift:0),i);
  }
  let edges=0,faces=0;
  const oldCounts=Array(n).fill(0),counts=Array.from({length:2},()=>Array(n).fill(0));
  const vacancies=[0,0,0];
  for(let x=0;x<vertices;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){
    edges++;oldCounts[i]+=f(x,i);
    check(f(x,i)+f(x^shift,i)===child(x,i,0)+child(x,i,1),'two-copy physical loads');
    for(let w=0;w<2;w++)counts[w][i]+=child(x,i,w);
    for(let j=i+1;j<n;j++)if(!(x&(1<<j))){
      const tables=[f,(v,k)=>child(v,k,0),(v,k)=>child(v,k,1)];
      tables.forEach((F,k)=>{
        const e=F(x,i)+F(x^(1<<j),i)+F(x,j)+F(x^(1<<i),j);
        check(e<4,'selector graph square');if(e===0)vacancies[k]++;
      });
      faces++;
    }
  }
  check([oldCounts,...counts].every(v=>v.every(t=>t===vertices/4)),'directional balance');
  check(vacancies[0]*16*n*(n-1)===faces*m*m&&vacancies[1]+vacancies[2]===0,'exact vacancy and coverage');
  return {n,m,h,edges,faces,vacancies};
}

function perturbedNeutral() {
  const C=cube(3), k0=2;
  // Use a genuine square-free neutral seed and a nonzero even translation.
  const t=3, translation=(x)=>C.edges.map(e=>C.edges.findIndex(f=>f.i===e.i&&(f.x===(e.x^x)||f.y===(e.x^x))));
  const g=translation(t), tr=Array.from({length:C.V},(_,x)=>translation(x));
  let G;
  for(let mask=0;mask<(1<<C.edges.length);mask++) {
    const H=C.edges.map((e,i)=>(mask>>i)&1);
    if(C.faces.every(F=>F.some(i=>!H[i])) && H.every((h,i)=>h+H[g[i]]===1)){G=H;break;}
  }
  check(G!==undefined,'neutral reference found');
  let trials=0,singleBlock=0,expanded=0,physicalEdges=0,squares=0;
  for(let change=0;change<1<<C.edges.length;change++) {
    const count=pop(change);
    if(count>2) continue;
    const H=G.map((h,e)=>h^((change>>e)&1));
    if(count===2&&H.reduce((x,y)=>x+y,0)!==G.reduce((x,y)=>x+y,0)) continue;
    const drift=H.map((h,e)=>h+H[g[e]]-1);
    const star=Array(C.V).fill(0);
    C.edges.forEach((e,i)=>{star[e.x]+=Math.abs(drift[i]);star[e.y]+=Math.abs(drift[i]);});
    const deltaMax=Math.max(...Array.from({length:C.V},(_,x)=>C.edges.filter((e,i)=>
      (e.x===x||e.y===x)&&H[i]!==G[i]).length));
    check(Math.max(...star)<=k0*deltaMax,'local edit-degree estimate');
    check(star.reduce((x,y)=>x+y,0)*C.edges.length<=C.V*k0*C.n*count,'mean edit estimate');
    const use=Math.max(...star)<=k0/2?[tr[0]]:tr;
    const half=use.length,physical=H.map((h,e)=>half+use.reduce((s,T)=>s+drift[T[e]],0));
    if(half===1)singleBlock++;else expanded++;
    const outputs=Array.from({length:2*half},(_,slot)=>C.edges.map(e=>e.p^+(slot>=half)));
    for(let bank=0;bank<2;bank++)for(const add of [0,1]){
      const need=physical.map((h,i)=>((C.edges[i].p^bank)!==add && (add?h>half:h<half))?Math.abs(h-half):0);
      const assigned=color(C,need,half);
      assigned.forEach((S,k)=>S.forEach(e=>{outputs[bank*half+k][e]=add;}));
    }
    physical.forEach((h,e)=>{
      check(outputs.reduce((u,v)=>u+v[e],0)===h,'neutral perturbation physical loads');physicalEdges++;
    });
    for(const E of outputs)for(const S of C.faces){
      const total=S.reduce((u,e)=>u+E[e],0);check(total>0&&total<4,'neutral perturbation coverage');squares++;
    }
    trials++;
  }
  return {trials,singleBlock,expanded,physicalEdges,squares};
}

function subgroupApproximations() {
  // The even shore of Q4 is a three-dimensional vector space.
  const m=8, spaces=[];
  for(let bits=0;bits<1<<m;bits++) {
    const U=Array.from({length:m},(_,i)=>i).filter(i=>bits&(1<<i));
    if(U.length>1&&(bits&1)&&U.every(i=>U.every(j=>bits&(1<<(i^j)))))spaces.push(U);
  }
  let rows=0,orbitChecks=0;
  for(let row=0;row<1<<m;row++) {
    if(pop(row)!==m/2)continue;
    for(const k of [2,4,8]) {
      let var4=0,error2=0,cases=0;
      for(const U of spaces.filter(S=>S.length===k)) for(let root=0;root<m;root++) {
        const value=U.reduce((s,z)=>s+((row>>(root^z))&1),0);
        var4+=(2*value-k)**2;error2+=Math.abs(2*value-k);cases++;orbitChecks++;
      }
      check(var4*(m-1)===cases*k*(m-k),'without-replacement orbit variance');
      check(error2*error2<=cases*cases*k,'orbit edit distance');
    }
    rows++;
  }
  return {rows,orbitChecks,nontrivialSubspaces:spaces.length};
}

function gaugeDiscrepancy() {
  let tests=0,weights=0;
  for(const n of [2,3]) {
    const C=cube(n);
    const gauge=Array.from({length:1<<C.V},(_,mask)=>C.edges.map(e=>
      (pop(e.x&((1<<e.i)-1))+((mask>>e.x)&1)+((mask>>e.y)&1))%2?1:-1));
    // The first pullback can be fixed to the identity by distributional symmetry.
    for(const map of C.maps)for(const F of [...C.edges.map((e,i)=>[i]),...C.faces]) {
      const picks=[...F,...F.map(e=>map[e])], counts=Array(C.edges.length).fill(0);
      picks.forEach(e=>counts[e]++);
      const variance=counts.reduce((v,c)=>v+c*c,0);
      let abs=0,sq=0,fourth=0;
      for(const row of gauge){
        const sum=picks.reduce((v,e)=>v+row[e],0);
        abs+=Math.abs(sum);sq+=sum**2;fourth+=sum**4;
      }
      check(sq===gauge.length*variance,'repeated edge variance');
      check(fourth<=9*gauge.length*variance**2,'fourth moment upper');
      check(9*abs**2>=gauge.length**2*picks.length,'absolute discrepancy lower');
      tests++;weights+=picks.length;
    }
  }
  return {tests,weightOccurrences:weights};
}
console.log(JSON.stringify({format:'variance-sensitive-matching-exchange-v1',moments:finiteMoments(),packings:packing(),positiveVacancy:positiveVacancyExample(),perturbedNeutral:perturbedNeutral(),subgroupApproximations:subgroupApproximations(),gaugeDiscrepancy:gaugeDiscrepancy()},null,2));
