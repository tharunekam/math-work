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
  const old=bank[n-1], target=bank[n];
  const parents=makeIndex(old,n-1),targets=makeIndex(target,n);
  const negative=n===7?makeIndex(Object.entries(excludedSeven),7):new Map();
  const cards=new Map();
  for(const [id,w] of old)for(let x=0;x<n-1;x++){
    const {sub,spoke}=deletion(n-1,w,x),g=describe(n-2,sub);
    const bucket=cards.get(g.key)||[];bucket.push({g,spoke});cards.set(g.key,bucket);
  }
  const totals={parents:0,distinct_spokes:0,two_deletion_gluings:0,failed_deletion:0,hereditary_pass:0,target:0,signed_negative:0,uncovered:0};
  const observed={}, forbidden={}, cap13Counts={}, survivors=[];
  const start=Date.now(); const rows=[];
  for(let j=first;j<Math.min(stop,old.length);j++){
    const [id,w]=old[j]; const {sub}=deletion(n-1,w,n-2), anchor=describe(n-2,sub), spokes=new Set();
    for(const c of cards.get(anchor.key)||[]){
      isos(c.g,anchor,(f,h)=>{const r=Array(n-2);for(let z=0;z<n-2;z++)r[f[z]]=h[c.spoke[z]];spokes.add(r.join(''));return false;});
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
        for(let x=0;x<n-2;x++)if(lookup(parents,n-1,deletion(n,W,x).sub)===null){valid=false;break;}
        if(!valid){totals.failed_deletion++;continue;}
        totals.hereditary_pass++;
        const c=lookup(targets,n,W);
        if(c!==null){
          kept++;totals.target++;observed[c]=(observed[c]||0)+1;
          if(n===10){
            const bins=[0,0,0,0,0];for(const colour of W)bins[colour]++;
            bins.sort((a,b)=>a-b);
            if(bins[4]<=13)cap13Counts[bins.join(',')]=(cap13Counts[bins.join(',')]||0)+1;
          }
          continue;
        }
        const f=lookup(negative,n,W);
        if(f!==null){neg++;totals.signed_negative++;forbidden[f]=(forbidden[f]||0)+1;continue;}
        totals.uncovered++; if(survivors.length<50)survivors.push({parent:id,new_edges:r,word:W});
      }
    }
    rows.push([id,spokes.size,kept,neg]);
    if(timed&&((j-first+1)%50===0))timed(j+1,Date.now()-start,totals);
  }
  return {n,first,stop:Math.min(stop,old.length),input_parent_classes:old.length,input_target_classes:target.length,totals,observed,forbidden,cap13Counts,survivors,rows};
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
if(digest(result)!=="1f9530d554f9fb2fd95438fe84363b41f326a17325a8e4bd9a16f80df1bf4ad5")throw Error("replay differs from the signed exhaustive transcript");
writeFileSync(outputPath,result);
