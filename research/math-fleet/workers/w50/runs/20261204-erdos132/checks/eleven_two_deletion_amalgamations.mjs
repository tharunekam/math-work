import {readFileSync} from 'node:fs';

const data = JSON.parse(readFileSync(new URL('../finite/ten-site-five-distance-words.json', import.meta.url), 'utf8'));
const catalogue = data.models.map(({index, word}) => ({i: index, w: [...word].map(Number)}));

function elevenAmalgamations(catalogue) {
  const palettes = []; function perm(prefix) { if(prefix.length===5){palettes.push(prefix);return;}for(let k=0;k<5;k++)if(!prefix.includes(k))perm([...prefix,k]); } perm([]);
  const matrices=catalogue.map(({w})=>{const m=Array.from({length:10},()=>Array(10).fill(-1));let k=0;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)m[i][j]=m[j][i]=w[k++];return m;});
  const cards=[];
  for(let g=0;g<matrices.length;g++)for(let x=0;x<10;x++){
    const m=matrices[g],vs=Array.from({length:10},(_,i)=>i).filter(i=>i!==x);
    const freq=[0,0,0,0,0],ds=vs.map(i=>{const h=[0,0,0,0,0];for(const j of vs)if(i!==j){h[m[i][j]]++;if(i<j)freq[m[i][j]]++;}return h;});
    cards.push({g,x,m,vs,freq,ds,signature:freq.slice().sort((a,b)=>a-b).join(',')});
  }
  const saved=new Map(),bad=new Map(),deckApproved=new Map(),degreesApproved=new Map();
  const histogram=values=>{let h=[0,0,0,0,0];for(const v of values)h[v]++;return h;};
  const signature=h=>h.slice().sort((a,b)=>a-b).join(',');
  const hists=new Set(catalogue.map(z=>signature(histogram(z.w))));
  const signatures=new Set(matrices.map(m=>m.map((_,i)=>signature(histogram(m[i].filter(v=>v>=0)))).sort().join(';')));
  let transports=0, trials=0, unorderedCardPairs=0,degreeCandidates=0;
  for(const A of cards)for(const B of cards) {
    if(A.signature!==B.signature)continue;
    unorderedCardPairs++;
    for(const color of palettes){
      if(A.freq.some((n,c)=>n!==B.freq[color[c]]))continue;
      const options=A.ds.map(d=>B.ds.map((e,j)=>d.every((n,c)=>e[color[c]]===n)?j:-1).filter(j=>j>=0));
      if(options.some(o=>!o.length))continue;
      const order=options.map((_,i)=>i).sort((a,b)=>options[a].length-options[b].length);
      const img=Array(9).fill(-1),used=Array(9).fill(false);
      function walk(depth){
        if(depth<9){
          const i=order[depth];
          for(const j of options[i]){
            if(used[j])continue;
            let ok=true;
            for(let k=0;k<depth;k++){const q=order[k];if(color[A.m[A.vs[i]][A.vs[q]]]!==B.m[B.vs[j]][B.vs[img[q]]]){ok=false;break;}}
            if(!ok)continue;
            img[i]=j;used[j]=true;walk(depth+1);used[j]=false;
          }
          return;
        }
        transports++;
        const newRow=Array(10).fill(-1);
        for(let i=0;i<9;i++)newRow[A.vs[i]]=color.indexOf(B.m[B.x][B.vs[img[i]]]);
        for(let between=0;between<5;between++){
          trials++;newRow[A.x]=between;
          const key=A.g+':'+newRow.join('');if(saved.has(key))continue;
          saved.set(key,true);
          const full=histogram(catalogue[A.g].w.concat(newRow));
          if(full.filter(v=>v<=11).length>1)continue;
          bad.set(key,full);
          const m=A.m.map((row,i)=>[...row,newRow[i]]);m.push([...newRow,-1]);
          let ok=true,degreeOK=true;
          for(let skip=0;skip<11;skip++){
            const removed=histogram(m[skip].filter(v=>v>=0));
            if(!hists.has(signature(full.map((v,c)=>v-removed[c])))){ok=false;break;}
            const ds=m.map((row,i)=>i===skip?null:signature(histogram(row.filter((v,j)=>v>=0&&j!==skip)))).filter(z=>z!==null);
            if(!signatures.has(ds.sort().join(';')))degreeOK=false;
          }
          if(ok){deckApproved.set(key,full);if(degreeOK){degreesApproved.set(key,full);degreeCandidates++;}}
        }
      }
      walk(0);
    }
  }
  return {source_rows:catalogue.map(z=>z.i),pointed_cards:cards.length,overlap_histogram_matches:unorderedCardPairs,ordered_transports:transports,one_edge_assignments:trials,distinct_extensions_in_base_order:saved.size,extensions_with_at_most_one_rare:bad.size,survive_all_deletion_histograms:deckApproved.size,survive_all_deletion_degree_multisets:degreesApproved.size,remaining:[...degreesApproved].slice(0,6)};
}

console.log(JSON.stringify(elevenAmalgamations(catalogue), null, 2));
