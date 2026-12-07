import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
function amalgamate(catalogue, order) {
  const anchorSize = order-2;
  const faceSize = order-1;
  const rows = catalogue.trim().split(/\n/).map(line => {
    const [id,kind,size,word] = line.trim().split(/\s+/);
    return {id:Number(id),kind,size:Number(size),word};
  });
  function pairs(n) {
    const result=[];
    for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) result.push([a,b]);
    return result;
  }
  function position(n,a,b) {
    if(a>b) [a,b]=[b,a];
    return a*(2*n-1-a)/2+b-a-1;
  }
  function permutations(n) {
    const result=[];
    function visit(prefix,occupied) {
      if(prefix.length===n) { result.push(prefix); return; }
      for(let i=0;i<n;i++) if(!(occupied & (1<<i))) visit([...prefix,i],occupied|(1<<i));
    }
    visit([],0);
    return result;
  }
  function normalized(word) {
    const names=new Map;
    return word.map(c=>{
      if(!names.has(c)) names.set(c,names.size);
      return names.get(c);
    }).join('');
  }
  const anchorEdges=pairs(anchorSize), faceEdges=pairs(faceSize), allEdges=pairs(order);
  const palettes=permutations(4), anchorOrders=permutations(anchorSize);
  const anchors=new Map(rows.filter(r=>r.kind==='K'&&r.size===anchorSize).map(r=>[r.word,r]));
  const faces=rows.filter(r=>r.kind==='K'&&r.size===faceSize);
  const targets=rows.filter(r=>r.size===order);
  const spokeBins=new Map, deletions=[];
  for(const face of faces) {
    const word=[...face.word].map(Number);
    for(let deleted=0;deleted<faceSize;deleted++) {
      const left=Array.from({length:faceSize},(_,i)=>i).filter(i=>i!==deleted);
      let matched=0;
      for(const order of anchorOrders) {
        const sites=order.map(i=>left[i]);
        const observed=anchorEdges.map(([a,b])=>word[position(faceSize,sites[a],sites[b])]);
        const anchor=anchors.get(normalized(observed));
        if(!anchor) continue;
        const target=[...anchor.word].map(Number);
        const bin=spokeBins.get(anchor.id)??new Map;
        spokeBins.set(anchor.id,bin);
        for(const hues of palettes) {
          if(!observed.every((c,i)=>hues[c]===target[i])) continue;
          const spoke=sites.map(v=>hues[word[position(faceSize,v,deleted)]]).join('');
          if(!bin.has(spoke)) bin.set(spoke,[face.id,[...sites,deleted],hues]);
          matched++;
        }
      }
      if(!matched) throw Error('No anchor for deletion '+face.id+'/'+deleted);
      deletions.push([face.id,deleted,matched]);
    }
  }
  function classify(word,models,n) {
    for(const model of models) for(const hues of palettes) {
      const prefix=[];
      function extend(occupied) {
        if(prefix.length===n) return [...prefix];
        const j=prefix.length;
        for(let site=0;site<n;site++) {
          if(occupied & (1<<site)) continue;
          if(!prefix.every((old,i)=>hues[word[position(n,old,site)]]===Number(model.word[position(n,i,j)]))) continue;
          prefix.push(site);
          const result=extend(occupied|(1<<site));
          prefix.pop();
          if(result) return result;
        }
      }
      const sites=extend(0);
      if(sites) return [model.id,sites,hues];
    }
  }
  const faceOrbits=new Set, memo=new Map;
  if(order<10) for(const p of permutations(faceSize)) {
    const slots=faceEdges.map(([a,b])=>position(faceSize,p[a],p[b]));
    for(const face of faces) faceOrbits.add(normalized(slots.map(j=>Number(face.word[j]))));
  }
  function allowed(face) {
    const key=normalized(face);
    if(order<10) return faceOrbits.has(key);
    if(!memo.has(key)) memo.set(key,Boolean(classify(face,faces,faceSize)));
    return memo.get(key);
  }
  const restrictions=Array.from({length:order},(_,deleted)=>{
    const sites=Array.from({length:order},(_,i)=>i).filter(i=>i!==deleted);
    return faceEdges.map(([a,b])=>position(order,sites[a],sites[b]));
  });
  let candidates=0;
  const survivors=[], counts=[], represented=new Set;
  for(const [anchorID,bin] of spokeBins) {
    const anchor=rows[anchorID];
    if(anchor.id!==anchorID) throw Error('Catalogue indices are discontinuous');
    const root=[...anchor.word].map(Number), spokes=[...bin.keys()].sort();
    const before=candidates, prior=survivors.length;
    for(let a=0;a<spokes.length;a++) for(let b=a;b<spokes.length;b++) for(let hue=0;hue<4;hue++) {
      const x=spokes[a],y=spokes[b];
      const full=allEdges.map(([i,j])=>j<anchorSize?root[position(anchorSize,i,j)]:
        i===anchorSize?hue:j===anchorSize?Number(x[i]):Number(y[i]));
      candidates++;
      if(!restrictions.every(slots=>allowed(slots.map(j=>full[j])))) continue;
      const chart=classify(full,targets,order);
      if(!chart) throw Error('Unrepresented '+order+'-site candidate '+full.join(''));
      survivors.push([anchorID,x,y,hue,...chart]);
      represented.add(chart[0]);
    }
    counts.push([anchorID,spokes.length,candidates-before,survivors.length-prior]);
  }
  const bins=[...spokeBins].map(([i,bin])=>[i,[...bin].sort(([a],[b])=>a<b?-1:a>b?1:0)]);
  return {order,face_roots:faces.map(r=>r.id),anchor_count:bins.length,all_face_deletions:deletions,
    anchor_statistics:counts,spokes:bins,total:candidates,after:survivors.length,
    forms:[...represented].sort((a,b)=>a-b),survivors};
}
function plan(report) {
  const bins=new Map(report.spokes);
  const admissible=new Map(report.face_roots.map(id=>[id,[]]));
  for(const [anchor,rows] of bins) for(const [spoke,[root,sites,palette]] of rows)
    admissible.get(root).push({anchor,spoke,sites,palette});
  const selected=new Set, covered=new Set;
  while(covered.size<admissible.size) {
    let best;
    for(const [anchor,rows] of bins) {
      const roots=new Set(rows.map(r=>r[1][0]).filter(i=>!covered.has(i)));
      if(!roots.size) continue;
      const cost=(1024+4*rows.length*roots.size)/roots.size;
      if(!best || cost<best.cost || (cost===best.cost&&anchor<best.anchor)) best={anchor,roots,cost};
    }
    if(!best) throw Error('Uncovered parent catalogue entry');
    selected.add(best.anchor);
    for(const root of best.roots) covered.add(root);
  }
  function assess(set) {
    let cases=0;
    const charts={};
    for(const [root,options] of admissible) {
      const chart=options.filter(v=>set.has(v.anchor)).sort((a,b)=>
        bins.get(a.anchor).length-bins.get(b.anchor).length || a.anchor-b.anchor ||
        (a.spoke<b.spoke?-1:a.spoke>b.spoke?1:0))[0];
      if(!chart) return {score:Infinity};
      charts[root]=chart;
      cases+=4*bins.get(chart.anchor).length;
    }
    return {score:1024*set.size+cases,cases,charts};
  }
  let best=assess(selected);
  while(true) {
    let change;
    for(const add of bins.keys()) for(const drop of [null,...selected]) {
      const next=new Set(selected);
      if(drop!==null) next.delete(drop);
      next.add(add);
      const trial=assess(next);
      if(trial.score<best.score&&(!change||trial.score<change.trial.score)) change={next,trial};
    }
    if(!change) break;
    selected.clear();
    for(const id of change.next) selected.add(id);
    best=change.trial;
  }
  return {anchors:[...selected].sort((a,b)=>a-b),cases:best.cases,charts:best.charts};
}
const [catalogue,destination]=process.argv.slice(2);
const raw=readFileSync(catalogue,'utf8');
if(digest(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e') throw Error('Catalogue checksum mismatch');
const levels={};
for(const n of [7,8,9,10]) {
  levels[n]=amalgamate(raw,n);
  levels[n].one_deletion=plan(levels[n]);
}
const out=JSON.stringify(levels)+'\n';
if(digest(out)!=='5352ed624e19b9ece00300c092919dd3892dd72d671326090cb87659763522ad') throw Error('Result checksum mismatch');
writeFileSync(destination,out);
