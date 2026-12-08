'use strict';
function anchoredStarTables(five,six,seven,fiveSiteHueLimit=5) {
  function perms(A){
    if(!A.length)return [[]];return A.flatMap((x,i)=>perms(A.filter((_,j)=>i!==j)).map(s=>[x,...s]));}
  const ix=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-1-i)/2+j-i-1;};
  function induce(w,n,vs){let a=[];for(let j=1;j<vs.length;j++)for(let i=0;i<j;i++)a.push(w[ix(n,vs[i],vs[j])]);return a;}
  function codec(vals){let map=[-1,-1,-1,-1,-1],used=0,id=0;for(const x of vals){if(map[x]<0)map[x]=used++;id=5*id+map[x];}return {map,used,id};}
  function dictionary(tab,cap){const a=new Set(),orders=perms(Array.from({length:tab.n},(_,i)=>i));
    for(const w of tab.patterns)if(Math.max(...w)<cap)for(const vs of orders)a.add(codec(induce(w,tab.n,vs)).id);
    return a;
  }
  const tables={5:dictionary(five,5),6:dictionary(six,4),7:dictionary(seven,4)},accepted=[];
  for(let id=0;id<seven.patterns.length;id++){
    const w=seven.patterns[id];if(Math.max(...w)>=4)continue;
    const tests=[];for(let m=0;m<128;m++){const vs=[0,1,2,3,4,5,6].filter(i=>(m>>i)&1);
      if(vs.length<4||vs.length>6)continue;
      const base=codec(induce(w,7,vs));
      tests.push({vs,...base,ub:vs.length===4?fiveSiteHueLimit:4,dict:tables[vs.length+1]});}
    tests.sort((a,b)=>a.vs.length-b.vs.length);
    let hits=[],kroot=Math.max(...w)+1,star=Array(7).fill(0);
    for(let raw=0;raw<78125;raw++){let u=raw;for(let i=0;i<7;i++){star[i]=u%5;u=Math.floor(u/5);}
      const okay=tests.every(t=>{let lab=t.map.slice(),used=t.used,x=t.id;for(const i of t.vs){
          const hue=star[i];if(lab[hue]<0)lab[hue]=used++;if(used>t.ub)return true;x=5*x+lab[hue];}
        return t.dict.has(x);
      });if(okay)hits.push(raw);
    }
    accepted.push({id,k:kroot,word:w.join(""),hits});
  }
  return accepted;
}
// Necessary Gram and deletion restrictions for eleven points extending seven sparse pins.
function elevenCensus(bank,roots,withWitnesses=false){
 const ids=n=>Array.from({length:n},(_,i)=>i),perm=s=>s.length?s.flatMap((v,i)=>perm(s.filter((_,j)=>i!==j)).map(t=>[v,...t])):[[]];
 const edge=(n,i,j)=>i<j?i*(2*n-i-1)/2+j-i-1:j*(2*n-j-1)/2+i-j-1;
 function edges(n,vs){return vs.flatMap((v,i)=>vs.slice(i+1).map(w=>edge(n,v,w)));}
 const sub=(n,k)=>{const rows=[];for(let m=0;m<2**n;m++){const v=ids(n).filter(i=>(m>>i)&1);if(v.length===k)rows.push(v);}return rows;};
 function signature(w,es){let lab=[-1,-1,-1,-1,-1],k=0,key=0;for(const e of es){let c=+w[e];if(lab[c]<0)lab[c]=k++;key=5*key+lab[c];}return [key,k];}
 const forbidden=new Map(),order=perm(ids(6)).map(v=>[v,edges(6,v)]);
 for(const [i,w] of bank.auxiliary_obstructions.entries())for(const [v,es] of order){const [key]=signature(w,es);if(!forbidden.has(key))forbidden.set(key,[i,v]);}
 const selectors=Object.fromEntries([8,9,10,11].map(n=>[n,sub(n,6).map(v=>[v,edges(n,v)])]));
 function classify(w,n){
  for(const [vs,es] of selectors[n]){const bad=forbidden.get(signature(w,es)[0]);if(bad){
   const pin=[];bad[1].forEach((v,i)=>pin[v]=vs[i]);return [bad[0],pin];}}
  return null;
 }
 const old=bank.seven.map(r=>r.word);
 function make(r,ss,cs){let w='';const n=7+ss.length;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
  w+=j<7?old[r][edge(7,i,j)]:i<7?String(Math.floor(ss[j-7]/5**i)%5):cs[edge(ss.length,i-7,j-7)];return w;}
 function subkey(ss,cs,drop){const keep=ids(ss.length).filter(i=>i!==drop);return keep.map(i=>ss[i]).join('.')+':'+keep.flatMap((v,i)=>keep.slice(i+1).map(w=>cs[edge(ss.length,v,w)])).join('');}
 const counts=[],results=[],obstructions=[],frequencyCases=[],acceptedLayers=[];
 for(const [r,root] of roots.entries()){
  if(root.word!==old[r])throw Error('seven-pin word order');let prev=new Set(),pairs=new Map(),singles=[],levels=[];
  for(let k=1;k<=4;k++){
   let generated=0,blocked=0,frequency=0;const out=new Set(),completed=[];
   function assess(ss,cs){const key=ss.join('.')+':'+cs;if(k>1&&ss.some((_,i)=>!prev.has(subkey(ss,cs,i))))return;
    generated++;const w=make(r,ss,cs),hist=Array(5).fill(0);for(const c of w)hist[+c]++;const demands=hist.filter(c=>c>0).map(c=>Math.max(0,12-c));if(demands.reduce((a,v)=>a+v,0)-Math.max(...demands)>55-w.length){if(withWitnesses)frequencyCases.push([r,ss,cs,hist]);frequency++;return;}const failure=classify(w,7+k);
    if(failure){blocked++;if(withWitnesses)obstructions.push([r,ss,cs,failure]);return;}
    out.add(key);if(withWitnesses)acceptedLayers.push([r,ss,cs]);if(k===1)singles.push(ss[0]);
    if(k===2){const key=ss.join('.');if(!pairs.has(key))pairs.set(key,[]);pairs.get(key).push(cs);}
    if(k===4){const hist=Array(5).fill(0);for(const c of w)hist[+c]++;completed.push({root:r,ss,cs,hist});}
   }
   if(k===1)for(const z of root.hits)assess([z],'');
   else{
    const rec=(ss,next)=>{
     if(ss.length===k){const opts=ss.flatMap((v,i)=>ss.slice(i+1).map(w=>k===2?['0','1','2','3','4']:(pairs.get(v+'.'+w)||[])));
      function word(p){if(p.length===opts.length){assess(ss,p);return;}for(const c of opts[p.length])word(p+c);}word('');return;}
     for(let j=next;j<singles.length;j++){const z=singles[j];if(k>2&&ss.some(v=>!pairs.has(v+'.'+z)))continue;rec([...ss,z],j+1);}
    };rec([],0);
   }
   levels.push({generated,frequency,blocked,kept:out.size});prev=out;if(k===4)results.push(...completed);
  }counts.push(levels);
 }
 return {counts,results,obstructions,...withWitnesses?{frequencyCases,acceptedLayers}:{}};
}

module.exports={anchoredStarTables,elevenCensus};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),bank=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-anchor-word-banks.json'),'utf8'));
 const form=(n,words)=>({n,patterns:words.map(w=>[...w].map(Number))});
 const roots=anchoredStarTables(form(5,bank.five),form(6,bank.six),form(7,bank.seven.map(r=>r.word)));
 const full=process.argv.includes('--full'),proof=elevenCensus(bank,roots,full);
 const sums=proof.counts[0].map((_,i)=>Object.fromEntries(['generated','frequency','blocked','kept'].map(k=>[k,proof.counts.reduce((s,r)=>s+r[i][k],0)])));
 if(roots.length!==36||proof.results.length||sums[3].generated!==91||sums[3].frequency!==91)throw Error('unaccounted eleven-site word');
 console.log(JSON.stringify(full?{roots,proof}:{roots:roots.length,levels:sums}));
}
