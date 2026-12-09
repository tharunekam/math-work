'use strict';
function twelveCensus(bank,roots,withWitnesses=false,only=null){
 const ids=n=>Array.from({length:n},(_,i)=>i),perm=s=>s.length?s.flatMap((v,i)=>perm(s.filter((_,j)=>i!==j)).map(t=>[v,...t])):[[]];
 const edge=(n,i,j)=>i<j?i*(2*n-i-1)/2+j-i-1:j*(2*n-j-1)/2+i-j-1;
 function edges(n,vs){return vs.flatMap((v,i)=>vs.slice(i+1).map(w=>edge(n,v,w)));}
 const sub=(n,k)=>{const rows=[];for(let m=0;m<2**n;m++){const v=ids(n).filter(i=>(m>>i)&1);if(v.length===k)rows.push(v);}return rows;};
 function signature(w,es){let lab=[-1,-1,-1,-1,-1],k=0,key=0;for(const e of es){let c=+w[e];if(lab[c]<0)lab[c]=k++;key=5*key+lab[c];}return [key,k];}
 const forbidden=new Map(),order=perm(ids(6)).map(v=>[v,edges(6,v)]);
 for(const [i,w] of bank.auxiliary_obstructions.entries())for(const [v,es] of order){const [key]=signature(w,es);if(!forbidden.has(key))forbidden.set(key,[i,v]);}
 const selectors=Object.fromEntries([8,9,10,11,12].map(n=>[n,sub(n,6).filter(v=>Array.from({length:n-7},(_,j)=>7+j).every(i=>v.includes(i))).map(v=>[v,edges(n,v)])]));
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
  if(only!==null && !only.includes(r)){counts.push([]);continue;}if(root.word!==old[r])throw Error('seven-pin word order');let prev=new Set(),pairs=new Map(),singles=[],levels=[];
  for(let k=1;k<=5;k++){
   let generated=0,blocked=0,frequency=0;const out=new Set(),completed=[];
   function assess(ss,cs){const key=ss.join('.')+':'+cs;if(k>1&&ss.some((_,i)=>!prev.has(subkey(ss,cs,i))))return;
    generated++;const w=make(r,ss,cs),hist=Array(5).fill(0);for(const c of w)hist[+c]++;const demands=hist.filter(c=>c>0).map(c=>Math.max(0,13-c));if(demands.reduce((a,v)=>a+v,0)-Math.max(...demands)>66-w.length){if(withWitnesses)frequencyCases.push([r,ss,cs,hist]);frequency++;return;}const failure=classify(w,7+k);
    if(failure){blocked++;if(withWitnesses)obstructions.push([r,ss,cs,failure]);return;}
    out.add(key);if(withWitnesses)acceptedLayers.push([r,ss,cs]);if(k===1)singles.push(ss[0]);
    if(k===2){const key=ss.join('.');if(!pairs.has(key))pairs.set(key,[]);pairs.get(key).push(cs);}
    if(k===5){const hist=Array(5).fill(0);for(const c of w)hist[+c]++;completed.push({root:r,ss,cs,hist});}
   }
   if(k===1)for(const z of root.hits)assess([z],'');
   else{
    const rec=(ss,next)=>{
     if(ss.length===k){const opts=ss.flatMap((v,i)=>ss.slice(i+1).map(w=>k===2?['0','1','2','3','4']:(pairs.get(v+'.'+w)||[])));
      function word(p){if(p.length===opts.length){assess(ss,p);return;}for(const c of opts[p.length])word(p+c);}word('');return;}
     for(let j=next;j<singles.length;j++){const z=singles[j];if(k>2&&ss.some(v=>!pairs.has(v+'.'+z)))continue;rec([...ss,z],j+1);}
    };rec([],0);
   }
   levels.push({generated,frequency,blocked,kept:out.size});prev=out;if(k===5)results.push(...completed);
  }counts.push(levels);
 }
 return {counts,results,obstructions,...withWitnesses?{frequencyCases,acceptedLayers}:{}};
}

module.exports=twelveCensus;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),root=__dirname;
 const bank=JSON.parse(fs.readFileSync(path.join(root,'seven-anchor-word-banks.json'))),star=JSON.parse(fs.readFileSync(path.join(root,'uncapped-existing-seven-star-rules.json'))),roots=star.rows.map(({r,kept})=>({word:bank.seven[r].word,hits:kept}));
 const report=twelveCensus(bank,roots,false,process.argv.length>2?process.argv.slice(2).map(Number):null),sums=Array.from({length:5},(_,i)=>Object.fromEntries(['generated','frequency','blocked','kept'].map(k=>[k,report.counts.reduce((s,rows)=>s+(rows[i]?.[k]||0),0)])));
 console.log(JSON.stringify({sums,terminal:report.results},null,2));}
