'use strict';
const certs=[["35afdbbee77ddbe47ebc","01234",4,"35ebdbfae77ddbe17eb6"],["35dedbcfe77bdbec7eb4","01234",4,"35dedbcfe77bdbe97eb4"],["369fbdeb7ed7e7e4bd7c","01234",4,"369fbdeb7ed7e7e4bd76"],["637d7e9fdb7ebdb8dbec","01234",4,"637d7e9fdb7ebdb8dbe9"],["725fbd6f7edbe7b8bddc","01234",4,"725fbd6f7edbe7b8bdd6"],["729fbdaf7ed7e7b4bddc","01234",4,"729fbdaf7ed7e7b4bdd6"],["736d7e9fdb6fbdf4dbac","01234",4,"37d6e7f9db6fe7f17ea6"],["736d7e9fdb6fbdf8dbac","01234",4,"734f7ebddb6fbdf2dbac"],["736d7e9fdb6fbdfcdba4","01234",4,"734f7ebddb6fbdf6dba4"],["736d7e9fdb6fbdfcdba8","01234",6,"736d7e9fdb6fbdfcdba1"],["73efdcbf79c7bff4e59c","01234",4,"73efdcbf79c7bff4e596"],["79a77e9fbd6fdb94bdfc","01234",4,"b56b7e9fbd6fdb61bdfc"],["79a77e9fbd6fdba4bdfc","01234",4,"79a77edbbd6fdba4bdf6"],["79a77e9fbd6fdbb4bddc","01234",4,"79a77e9fbd6fdbb4bdd6"],["79a77e9fbd6fdbb4bdec","01234",4,"79a77edbbd6fdbb4bde6"],["79eff69ff9e73d7497dc","01234",4,"79eff69ff9e797743dd6"],["79eff69ff9e73dd4977c","01234",4,"79eff69ff9e797743dd6"],["79eff69ff9e73e7497dc","01234",4,"f1ef7e9ff9e79b743dd6"],["79eff69ff9e73ed4977c","01234",4,"f1ef7e9ff9e79b743dd6"],["79eff69ff9e73f7495dc","01234",4,"79eff69ff9e73f7495d6"],["79eff69ff9e73f7496dc","01234",4,"f1ef7e9ff9e79f7439d6"],["79eff69ff9e73fd4957c","01234",4,"79eff69ff9e73f7495d6"],["79eff69ff9e73fd4967c","01234",4,"f1ef7e9ff9e79f7439d6"],["79effe97f1ef3d7497dc","01234",4,"79effe97f1ef97743dd6"],["79effe97f1ef3dd4977c","01234",4,"79effe97f1ef97d43d76"],["7beddeb7f3cf9ff4c69c","01234",4,"b7deed7bf3cf6ff1c69c"],["7bedf69fdbe7b7dc2e74","01234",4,"7bedf69fdbe7b7d62e74"],["f1effe1ff1ef3dd4977c","01234",4,"79effe97f1ef97d43d76"],["f3cffc3ff3cf3ffc6994","01234",4,"7beddeb7f3cf9ff66994"],["f69ff96ff69f3dd46bbc","01234",4,"6fdbbdf6f69f6dd1cbb6"],["f69ff96ff69f3dd86bbc","01234",4,"f69ff96ff69f3dd26bbc"],["f69ff96ff69f3ddc6bb4","01234",4,"f69ff96ff69f3dd66bb4"],["f69ff96ff69f3ddc6bb8","01234",4,"f69ff96ff69f3dd66bb8"],["f69ff96ff69f3dec6bb4","02134",6,"f69f7bedd6b7bd6e6bb4"],["f69ff96ff69f3dec6bb8","03214",16,"e7dbf83fb7de79ede378"],["f69ff96ff69f3dec9774","03214",26,"7ebdf2cfdeb7b5ded3b4"],["f69ff96ff69f3dec9778","02134",0,"deb7f96f7eadb5de9778"],["f69ff96ff69f3dfc6b94","01234",4,"7ebddbe7f69f9df66b94"],["f69ff96ff69f3dfc6b98","01234",22,"deb7f96f7ebdb7d6699c"],["f69ff96ff69f3dfc6ba4","01234",26,"e7dbbd7ef69f6fd969b4"],["f69ff96ff69f3dfc6ba8","01234",16,"f69f6ff99ff6fc3da96a"],["f69ff96ff69f3ffc6994","01234",4,"7ebddbe7f69f9ff66994"],["f69ff96ff69f3ffc6998","01234",4,"7ebddbe7f69f9ff69668"],["f69ff96ff69f3ffc69a8","01234",14,"f69f7beddeb7bd7e6994"],["f69ff96ff69f3ffc6aa8","01234",6,"f69ff96ff69f3ffc6aa1"]];
const seven={"base":"1eebebb4b77d7ddb7bbebee92dd7d779f69fc967f96ff69ef96fc697f69ff96ef69fc967f96ff69e9556fffe3ffc6aa93ffc699696693ffd","K":"1eebebb4b77d7ddb7bbebee92dd7d779f96fc697f69ff96ef69fc967f96ff69ef96fc697f69ff94e9556fffe3ffc6aa93ffc699696693ffd","t":1,"deleted":132};

function qGeom(n) {
  const row=2**(n-1), N=n*row, E=[], F=[];
  function idx(x,i){return i*row+(x%2**i)+2**i*Math.floor(x/2**(i+1));}
  for(let x=0;x<2**n;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){
    E[idx(x,i)]=[x,i];
    for(let j=i+1;j<n;j++) if(!(x&(1<<j)))
      F.push([idx(x,i),idx(x^(1<<j),i),idx(x,j),idx(x^(1<<i),j)]);
  }
  return {N,F,E,idx,n};
}
function solveEx(c,H,J,mirror=null,maxBudget=10000) {
  const {N,F}=c, U=Int8Array.from(H,(a,i)=>a|J[i]),C=Int8Array.from(H,(a,i)=>a&J[i]);
  const par=Array.from(H,(_,i)=>i);
  function root(i){let r=i;while(par[r]!==r)r=par[r];while(par[i]!==i){let t=par[i];par[i]=r;i=t;}return r;}
  // Variables are flip bits relative to H. Any forced opposite colors imply equal switch bits.
  function unite(i,j){i=root(i);j=root(j);if(i!==j)par[j]=i;}
  const hard=F.filter(f=>f.every(i=>U[i])).map(f=>f.filter(i=>!C[i]));
  for(const h of hard)if(h.length===2){if(H[h[0]]===H[h[1]])throw 'bad parents';unite(...h);}
  if(mirror)for(let i=0;i<N;i++)if(H[i]!==J[i])unite(i,mirror[i]);
  const roots=Array.from(new Set([...Array(N).keys()].filter(i=>U[i]&&!C[i]).map(root)));
  const ids=new Map(roots.map((r,i)=>[r,i+1]));
  const edgeLit=i=>ids.get(root(i))*(H[i]?-1:1); // signed red indicator, true with flip=1 at positive literal.
  function lits(f){return [...new Set(f.map(edgeLit))];}
  function taut(l){return l.some(x=>l.includes(-x));}
  const constraints=hard.map(lits).filter(l=>!taut(l)).flatMap(l=>[l,l.map(x=>-x)]);
  const cand=F.filter(f=>f.every(i=>!C[i])&&f.some(i=>U[i])&&!f.every(i=>U[i]))
      .map(f=>({f,l:lits(f.filter(i=>U[i]))})).filter(o=>!taut(o.l));
  const stat={components:roots.length,hard:constraints.length/2,faces:cand.length,nodes:0,skipped:0};
  if(!cand.length)return stat;
  const vars=roots.length;
  function rec(state) {
    if(stat.nodes>=maxBudget)throw Error('solver node budget reached');
    stat.nodes++;
    let shortest=null;
    for(;;) {
      let changed=false;
      shortest=null;
      for(const clause of constraints){
        let sat=false,free=[];
        for(const v of clause){let a=state[Math.abs(v)];if(a===0)free.push(v);else if(a===Math.sign(v)){sat=true;break;}}
        if(sat)continue;
        if(!free.length)return false;
        if(free.length===1){state[Math.abs(free[0])]=Math.sign(free[0]);changed=true;}
        else if(!shortest||free.length<shortest.length)shortest=free;
      }
      if(!changed)break;
    }
    if(!shortest)return state;
    const k=Math.abs(shortest[0]);
    for(const val of [-1,1]){let more=state.slice();more[k]=val;let out=rec(more);if(out!==false)return out;}
    return false;
  }
  for(const {f,l} of cand) {
    if(stat.nodes>=maxBudget){stat.skipped++;continue;}
    let s=new Int8Array(vars+1);
    for(const v of l)s[Math.abs(v)]=-Math.sign(v);
    const got=rec(s);
    if(!got)continue;
    const K=Array.from(H,(v,i)=>C[i]||(!U[i]?0:(v^(got[ids.get(root(i))]===1?1:0))));
    const L=Array.from(K,(v,i)=>C[i]||(!U[i]?0:1-v));
    const hist=g=>{let a=[0,0,0,0,0];for(const f of F)a[f.reduce((s,i)=>s+g[i],0)]++;return a;};
    function mask(g){let b=0n;for(let i=0;i<N;i++)if(g[i])b|=1n<<BigInt(i);return b.toString(16).padStart(Math.ceil(N/4),'0');}
    const hK=hist(K),hL=hist(L),eK=K.reduce((a,b)=>a+b,0), eL=L.reduce((a,b)=>a+b,0);
    if(hK[4]||hL[4]||!hK[0])throw 'bad verify';
    return {...stat,K:mask(K),L:mask(L),J:mask(J),f,hK,hL,eK,eL};
  }
  return stat;
}
function genImage(c,H,perm,t){
 const bit=(x,i)=>(x>>i)&1, J=new Uint8Array(c.N), map=[];
 for(let d=0;d<c.N;d++){const [x,i]=c.E[d];let y=t;for(let k=0;k<c.n;k++)if(bit(x,k))y^=1<<perm[k];
   const j=c.idx(y,perm[i]);map[d]=j;J[j]=H[d];}
 return {J,map};
}
function seedBits(s,N){const h=BigInt('0x'+s);return Uint8Array.from({length:N},(_,i)=>Number((h>>BigInt(i))&1n));}

function validatePair(c,H,K,perm,t) {
  const {J,map}=genImage(c,H,perm,t), L=genImage(c,K,perm,t).J, summary=[];
  for(let i=0;i<c.N;i++) {
    if(map[map[i]]!==i||H[i]+J[i]!==K[i]+L[i])throw Error('involution/multiplicity mismatch');
  }
  for(const g of [H,J,K,L]) {
    const faces=[0,0,0,0,0];
    for(const f of c.F)faces[f.reduce((a,i)=>a+g[i],0)]++;
    if(faces[4])throw Error('full square');
    summary.push({edges:g.reduce((a,b)=>a+b,0),empty:faces[0]});
  }
  if(!summary.every(z=>z.edges===summary[0].edges)||!summary[0].empty||
    summary[1].empty!==summary[0].empty||summary[2].empty||summary[3].empty)
      throw Error('edge/vacancy conclusion');
  return summary;
}
function validateFive(records) {
  const c=qGeom(5), source=[...records].map(x=>x.graph.slice(2)).sort();
  if(JSON.stringify(source)!==JSON.stringify(certs.map(x=>x[0]).sort()))throw Error('catalogue mismatch');
  let translations=0;
  for(const [h,p,t,k] of certs) {
    const check=validatePair(c,seedBits(h,c.N),seedBits(k,c.N),[...p].map(Number),t);
    if(check[0].edges!==55||check[0].empty!==1)throw Error('five-cube source');
    translations+=p==='01234'?1:0;
  }
  return {classes:certs.length,translations,involutionsWithCoordinatePermutation:certs.length-translations,
    incomingVacanciesPerParent:1,outgoingVacanciesPerChild:0,edgesPerGraph:55};
}
function validateSeven(masks) {
  const c=qGeom(7), id=[0,1,2,3,4,5,6], seeds=masks.map(s=>seedBits(s,c.N));
  if(seeds.length!==544)throw Error('seven-cube input catalogue size');
  for(const H of seeds) {
    if(H.reduce((a,b)=>a+b,0)!==304 || c.F.some(f=>f.every(i=>H[i])||f.every(i=>!H[i])))
      throw Error('seven-cube source');
  }

  const punctures={parents:0,puncturesWithVacancies:0,minimumSafe:Infinity,maximumSafe:0,maximumCreatedVacancies:0};
  for(const h of seeds) {
    const lost=new Uint8Array(c.N);
    for(const face of c.F){const a=face.filter(i=>h[i]);if(a.length===1)lost[a[0]]++;}
    const safe=h.reduce((s,b,i)=>s+Number(b&&!lost[i]),0);
    const v=h.findIndex((b,i)=>b&&!lost[i]);
    if(v<0)throw Error('no safe puncture');
    const [y,j]=c.E[v];
    for(let u=0;u<c.N;u++)if(lost[u]){
      const [x,i]=c.E[u],swap=z=>i===j?z:z^(((((z>>i)^(z>>j))&1))*((1<<i)|(1<<j)));
      let t=y^swap(x);
      if(i!==j&&(((t>>i)^(t>>j))&1))t^=1<<j;
      if(swap(t)!==t||c.idx(swap(x)^t,j)!==v||c.idx(swap(y)^t,i)!==u)
        throw Error('involution on the two punctures');
      punctures.puncturesWithVacancies++;
    }
    punctures.parents++;punctures.minimumSafe=Math.min(punctures.minimumSafe,safe);
    punctures.maximumSafe=Math.max(punctures.maximumSafe,safe);
    punctures.maximumCreatedVacancies=Math.max(punctures.maximumCreatedVacancies,...lost);
  }
  const near=seedBits(seven.base,c.N);
  if(!near[seven.deleted])throw Error('deleted edge absent');
  near[seven.deleted]=0;
  const nearSummary=validatePair(c,near,seedBits(seven.K,c.N),id,seven.t);
  const initial=()=>({pairs:0,candidateFaces:0,nodes:0,skipped:0,maxComponents:0});
  function process(stats,H,J) {
    const r=solveEx(c,H,J,null,200);
    if(r.K||r.skipped)throw Error('unexpected satisfying coloring or incomplete search');
    stats.pairs++;stats.candidateFaces+=r.faces;stats.nodes+=r.nodes;stats.skipped+=r.skipped;
    stats.maxComponents=Math.max(stats.maxComponents,r.components);
  }
  const translation=initial(), general=initial();
  for(let k=0;k<seeds.length;k+=7)for(let t=1;t<128;t++)
    process(translation,seeds[k],genImage(c,seeds[k],id,t).J);
  let state=802531212;
  const rng=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state;};
  for(let k=0;k<10000;k++) {
    const a=rng()%seeds.length,b=rng()%seeds.length,perm=id.slice();
    for(let i=6;i>=1;i--){const j=rng()%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
    process(general,seeds[a],genImage(c,seeds[b],perm,rng()%128).J);
  }
  return {nearSummary,punctures,translation,general,maximumPairsWithUncoveredChild:0};
}
const fs=require('node:fs');
const quint=JSON.parse(fs.readFileSync(process.argv[2]||'q5_empty55_direction_paths.json','utf8'));
const sevenMasks=fs.readFileSync(process.argv[3]||'q7_extended_classes.txt','utf8').trim().split(/\s+/);
console.log(JSON.stringify({format:'complementary-exchange-v1',five:validateFive(quint.witnesses),
  seven:validateSeven(sevenMasks)},null,2));
