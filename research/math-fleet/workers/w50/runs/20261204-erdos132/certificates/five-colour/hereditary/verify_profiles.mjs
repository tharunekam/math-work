function verifyLevel(n, bank, excludedSeven, first=0, stop=Infinity, timed=null) {
  // Words use upper-triangular row-major vertex order.
  const vertices = k => Array.from({length:k},(_,i)=>i);
  const idx = (k,i,j) => i<j ? i*(2*k-i-1)/2+j-i-1 : j*(2*k-j-1)/2+i-j-1;
  const perms = xs => xs.length ? xs.flatMap(x=>perms(xs.filter(v=>v!==x)).map(p=>[x,...p])) : [[]];
  const hues = perms(vertices(5));
  function describe(k,w) {
    const v=vertices(k), indices=vertices(5), d=v.map(()=>[0,0,0,0,0]), totals=[0,0,0,0,0];
    const mat=v.map(()=>Array(k).fill(-1));
    let k1=0;
    for(let i=0;i<k;i++)for(let j=i+1;j<k;j++) {
      const c=w[k1++];mat[i][j]=mat[j][i]=c;totals[c]++;d[i][c]++;d[j][c]++;
    }
    const cs=indices.map(c=>d.map(row=>row[c]).sort((a,b)=>a-b).join(''));
    const site=v.map(i=>indices.map(c=>cs[c]+'='+d[i][c]).sort().join('/'));
    const key=[...cs].sort().join(',')+';'+[...site].sort().join(';');
    return {k,w,mat,d,site,cs,key,totals};
  }
  function deletion(k,w,x) {
    const old=vertices(k).filter(i=>i!==x), sub=[], spoke=old.map(i=>w[idx(k,i,x)]);
    for(let i=0;i<old.length;i++)for(let j=i+1;j<old.length;j++)sub.push(w[idx(k,old[i],old[j])]);
    return {sub,spoke};
  }
  // Search actual bijections. Every signature test above is an invariant and only filters.
  function isos(a,b,cb) {
    if(a.key!==b.key)return false;
    for(const h of hues){
      if(!h.every((v,c)=>a.cs[c]===b.cs[v]))continue;
      const domain=a.w.length&&vertices(a.k).map(i=>vertices(a.k).filter(j=>a.site[i]===b.site[j]&&h.every((v,c)=>a.d[i][c]===b.d[j][v])));
      if(domain.some(xs=>!xs.length))continue;
      const order=vertices(a.k).sort((i,j)=>domain[i].length-domain[j].length);
      const f=Array(a.k).fill(-1);
      function dfs(t,used) {
        if(t===order.length)return cb(f,h);
        const i=order[t];
        for(const j of domain[i])if(!(used>>j&1)){
          let ok=true;
          for(let q=0;q<t;q++){const u=order[q];if(h[a.mat[i][u]]!==b.mat[j][f[u]]){ok=false;break;}}
          if(ok){f[i]=j;if(dfs(t+1,used|(1<<j)))return true;}
        }
        f[i]=-1;return false;
      }
      if(dfs(0,0))return true;
    }return false;
  }
  function makeIndex(rows,k){
    const index=new Map();
    for(const [id,word] of rows){const g=describe(k,word);const bucket=index.get(g.key)||[];bucket.push({id,g});index.set(g.key,bucket);}
    return index;
  }
  function lookup(index,k,w) {
    const g=describe(k,w),bucket=index.get(g.key)||[];
    for(const r of bucket)if(isos(r.g,g,()=>true))return r.id;
    return null;
  }
  function terminalWitness(index,k,w){
    const g=describe(k,w);
    for(const row of index.get(g.key)||[]){
      let witness=null;
      isos(row.g,g,(f,h)=>{witness={id:row.id,sites:f.reduceRight((v,z)=>16*v+z,0),hues:h.reduceRight((v,z)=>16*v+z,0)};return true;});
      if(witness)return witness;
    }
    return null;
  }
  function possible(index,k,w) {
    const b=describe(k,w), opts=index.get(b.key)||[],v=vertices(k),idH=[0,1,2,3,4];
    function invariant(g,h){
      const rows=g.d.map(z=>{const a=Array(5);h.forEach((y,x)=>a[y]=z[x]);return a.join('');});
      return v.map(i=>rows[i]+':'+v.filter(j=>j!==i).map(j=>h[g.mat[i][j]]+rows[j]).sort().join('/')).sort().join(';');
    }
    if(!opts.length)return null;
    const target=invariant(b,idH);
    for(const r of opts)for(const h of hues){
      if(!h.every((z,c)=>r.g.cs[c]===b.cs[z]))continue;
      if(invariant(r.g,h)===target)return r.id;
    }return null;
  }
  const old=bank[n-1], target=bank[n];
  const parents=makeIndex(old,n-1),targets=makeIndex(target,n);
  const negative=n===7?makeIndex(Object.entries(excludedSeven),7):new Map();
  const cards=new Map();
  for(const [id,w] of old)for(let x=0;x<n-1;x++){
    const {sub,spoke}=deletion(n-1,w,x),g=describe(n-2,sub);
    const bucket=cards.get(g.key)||[];bucket.push({g,spoke});cards.set(g.key,bucket);
  }
  const totals={parents:0,distinct_spokes:0,two_deletion_gluings:0,failed_deletion:0,hereditary_pass:0,target:0,signed_negative:0,uncovered:0};
  const observed={}, forbidden={}, cap13Counts={}, survivors=[],embeddings=[];
  const start=Date.now(); const rows=[];
  for(let j=first;j<Math.min(stop,old.length);j++){
    const [id,w]=old[j]; const {sub}=deletion(n-1,w,n-2), anchor=describe(n-2,sub), spokes=new Set();
    for(const c of cards.get(anchor.key)||[]){
      const a=c.g, b=anchor, v=vertices(n-2);
      function signatures(g,h) {
        const rows=g.d.map(z=>{const row=Array(5);h.forEach((y,x)=>row[y]=z[x]);return row.join('');});
        return v.map(i=>rows[i]+':'+v.filter(j=>j!==i).map(j=>h[g.mat[i][j]]+rows[j]).sort().join('/'));
      }
      const target=signatures(b,[0,1,2,3,4]);
      for(const h of hues){
        if(!h.every((z,k)=>a.cs[k]===b.cs[z]))continue;
        const src=signatures(a,h),groups=new Map();
        for(const j of v){
          if(!groups.has(src[j]))groups.set(src[j],[0,0,0,0,0]);
          groups.get(src[j])[h[c.spoke[j]]]++;
        }
        function incidence(g,spoke,hue){
          const c=new Uint8Array(125);
          for(let i=0;i<g.k;i++)for(let j=i+1;j<g.k;j++){
            const d=hue[g.mat[i][j]]*25,a=spoke[i],b=spoke[j];c[d+5*a+b]++;c[d+5*b+a]++;
          }
          return c;
        }
        const required=incidence(a,c.spoke.map(z=>h[z]),h);
        const slots=target.map(z=>groups.get(z));
        if(slots.some(z=>z===undefined))continue;
        function walk(i,s){
          if(i===slots.length){const trial=incidence(b,[...s].map(Number),[0,1,2,3,4]);if(trial.every((v,z)=>v===required[z]))spokes.add(s);return;}
          for(let colour=0;colour<5;colour++)if(slots[i][colour]){
            slots[i][colour]--;walk(i+1,s+colour);slots[i][colour]++;
          }
        }walk(0,'');
      }
    }
    totals.parents++;totals.distinct_spokes+=spokes.size;
    let kept=0,neg=0;
    for(const key of spokes){
      const partial=Array.from(key,Number);
      for(let end=0;end<5;end++){
        totals.two_deletion_gluings++;
        const r=[...partial,end], W=[];
        for(let i=0;i<n-1;i++){
          for(let k=i+1;k<n-1;k++)W.push(w[idx(n-1,i,k)]);
          W.push(r[i]);
        }
        let valid=true;
        // Deletions n-1 and n-2 were enforced by construction.
        for(let x=0;x<n-1;x++)if(possible(parents,n-1,deletion(n,W,x).sub)===null){valid=false;break;}
        if(!valid){totals.failed_deletion++;continue;}
        totals.hereditary_pass++;
        const positive=terminalWitness(targets,n,W);
        if(positive!==null){
          const c=positive.id;
          embeddings.push([id,r.reduceRight((v,z)=>5*v+z,0),0,c,positive.sites,positive.hues]);
          kept++;totals.target++;observed[c]=(observed[c]||0)+1;
          if(n===10){
            const bins=[0,0,0,0,0];for(const colour of W)bins[colour]++;
            bins.sort((a,b)=>a-b);
            if(bins[4]<=13)cap13Counts[bins.join(',')]=(cap13Counts[bins.join(',')]||0)+1;
          }
          continue;
        }
        const signed=terminalWitness(negative,n,W);
        if(signed!==null){const f=signed.id;embeddings.push([id,r.reduceRight((v,z)=>5*v+z,0),1,f,signed.sites,signed.hues]);neg++;totals.signed_negative++;forbidden[f]=(forbidden[f]||0)+1;continue;}
        totals.uncovered++; if(survivors.length<50)survivors.push({parent:id,new_edges:r,word:W});
      }
    }
    rows.push([id,spokes.size,kept,neg]);
    if(timed&&((j-first+1)%50===0))timed(j+1,Date.now()-start,totals);
  }
  return {n,first,stop:Math.min(stop,old.length),input_parent_classes:old.length,input_target_classes:target.length,totals,observed,forbidden,cap13Counts,survivors,rows,embeddings};
}
import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const [inputPath, outputPath] = process.argv.slice(2);
const input = readFileSync(inputPath);
const digest = text => createHash("sha256").update(text).digest("hex");
if (digest(input) !== "9d1befed2dd6c8eb527866ff2883861416d30991597feaab7887b9bcaaaf8087") throw Error("catalogue subset or signed negative bank was modified");
const {models,excludedSeven} = JSON.parse(input);
const out = [7,8,9,10].map(n=>verifyLevel(n,models,excludedSeven));
for (const r of out) {
  if (r.totals.uncovered || Object.keys(r.observed).length!==r.input_target_classes) throw Error("coverage failed at "+r.n);
  console.log(JSON.stringify({n:r.n, totals:r.totals, capped:r.cap13Counts}));
}
const result=JSON.stringify(out)+"\n";
if(digest(result)!=="77af1e3480518efa008896a895688ad34dc8613ef0fb580329a500a2272e18ab")throw Error("replay differs from the signed exhaustive transcript");
writeFileSync(outputPath,result);
