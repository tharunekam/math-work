import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'

function classes(blocks,cols){
  const rows=blocks.length,through=Array.from({length:cols},()=>[]),covered=new Uint8Array(cols),blocked=new Int16Array(rows),chosen=[],out=[];
  for(let i=0;i<rows;i++)for(const x of blocks[i])through[x].push(i);
  function visit(remaining){
    if(remaining===0){out.push(chosen.slice());return;}
    let cand=null;
    for(let x=0;x<cols;x++)if(!covered[x]){
      const a=[];for(const i of through[x])if(!blocked[i])a.push(i);
      if(!a.length)return;
      if(!cand||a.length<cand.length)cand=a;
    }
    for(const row of cand){
      chosen.push(row);for(const x of blocks[row]){covered[x]=1;for(const i of through[x])blocked[i]++;}
      visit(remaining-blocks[row].length);
      for(const x of blocks[row]){covered[x]=0;for(const i of through[x])blocked[i]--;}chosen.pop();
    }
  }
  visit(cols);return out;
}
function resolutions(B,idx){
  const anchor=B[idx],outside=Array.from({length:66},(_,i)=>i).filter(x=>!anchor.includes(x));
  const ids=[],frags=[];
  for(let i=0;i<B.length;i++)if(i!==idx&&B[i].some(x=>anchor.includes(x))){ids.push(i);frags.push(B[i].filter(x=>!anchor.includes(x)).map(x=>outside.indexOf(x)));}
  if(frags.length!==72||frags.some(b=>b.length!==5))throw Error('invalid source pencil');
  const covers=classes(frags,60),res=classes(covers,72);
  return {ids,frags,covers,res,outside};
}
function check(B){
  if(B.length!==143)throw Error('block count');
  const n=new Uint8Array(66*66);
  for(const b of B){if(b.length!==6||new Set(b).size!==6)throw Error('size');for(const x of b)for(const y of b)if(x<y)n[x*66+y]++;}
  for(let x=0;x<66;x++)for(let y=x+1;y<66;y++)if(n[x*66+y]!==1)throw Error('pair '+x+' '+y);
}

function weightWords(B,wt){
  const a=B.map(b=>b.reduce((s,x)=>s|(1n<<BigInt(x)),0n)),pivot=[];
  let rank=0;
  for(let c=0;c<66;c++){const bit=1n<<BigInt(c);let row=rank;
    while(row<a.length&&!(a[row]&bit))row++;
    if(row===a.length)continue;
    [a[rank],a[row]]=[a[row],a[rank]];
    for(let i=0;i<a.length;i++)if(i!==rank&&(a[i]&bit))a[i]^=a[rank];
    pivot.push(c);rank++;
  }
  const free=Array.from({length:66},(_,i)=>i).filter(c=>!pivot.includes(c)),basis=[];
  for(const c of free){let h=1n<<BigInt(c);for(let i=0;i<rank;i++)if(a[i]&(1n<<BigInt(c)))h|=1n<<BigInt(pivot[i]);basis.push(h);}
  const W=[],pops=x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
  let word=0n;for(let i=1;i<2**basis.length;i++){const k=31-Math.clz32(i&-i);word^=basis[k];if(pops(word)===wt)W.push(Array.from({length:66},(_,j)=>j).filter(j=>word&(1n<<BigInt(j))));}
  return W;
}

function wordOrbits(W,gens){const found=new Set,selected=[];for(const word of W){const first=word.join();if(found.has(first))continue;const q=[word];found.add(first);for(let i=0;i<q.length;i++)for(const g of gens){const w=q[i].map(x=>g[x]).sort((x,y)=>x-y),k=w.join();if(!found.has(k)){q.push(w);found.add(k);}}selected.push({word,size:q.length});}if(found.size!==W.length)throw Error('group does not preserve words');return selected;}
function holeCandidates(B,S){
 const q=B.map((b,idx)=>({idx,ins:b.filter(x=>S.includes(x)),ext:b.filter(x=>!S.includes(x))})),four=q.filter(r=>r.ins.length===4),two=q.filter(r=>r.ins.length===2);
 const out=[];
 for(const A of four){const E=Array.from({length:66},(_,i)=>i).filter(x=>!S.includes(x)&&!A.ext.includes(x));const T=two.filter(r=>r.ext.every(x=>E.includes(x)));
 const C=classes(T.map(r=>r.ext.map(x=>E.indexOf(x))),48).map(row=>row.map(i=>two.indexOf(T[i])));
 out.push({A,eligible:T.length,covers:C});}
 return {four,two,out};
}

function eighteen(B,S){
 const ext=Array.from({length:66},(_,i)=>i).filter(x=>!S.includes(x));
 const rows=B.map((b,idx)=>({idx,ins:b.filter(x=>S.includes(x)),outside:b.filter(x=>!S.includes(x))}));
 const box=rows.filter(r=>r.ins.length===6),two=rows.filter(r=>r.ins.length===2);
 if(box.length!==3||two.length!==108)throw Error('different trace');
 const pencils=classes(two.map(r=>r.outside.map(x=>ext.indexOf(x))),48);
 return {pencils,box,two};
}
function recover18(B,S){
 const {pencils,box,two}=eighteen(B,S);
 const sets=pencils.map(row=>new Set(row)),n=sets.length;
 const meet=sets.map(a=>sets.map(b=>[...a].filter(x=>b.has(x)).length));
 const bit=sets.map((_,i)=>1n<<BigInt(i));
 const single=meet.map(a=>a.reduce((t,x,j)=>x===1?t|bit[j]:t,0n));
 const groups=[];
 function visit(cand,chosen,mask,common){
  const need=6-chosen.length;
  if(!need){groups.push({p:chosen.slice(),mask,common});return;}
  for(let k=0;k<=cand.length-need;k++){const x=cand[k];chosen.push(x);visit(cand.slice(k+1).filter(y=>!meet[x][y]),chosen,mask|bit[x],common&single[x]);chosen.pop();}
 }
 visit(sets.map((_,i)=>i),[],0n,(1n<<BigInt(n))-1n);
 const nb=groups.map((g,i)=>{const t=[];for(let j=i+1;j<groups.length;j++)if((groups[j].mask&g.common)===groups[j].mask)t.push(j);return t;});
 const hits=[];for(let i=0;i<groups.length;i++)for(const j of nb[i])for(const k of nb[j])if((groups[k].mask&groups[i].common)===groups[k].mask)hits.push([i,j,k]);
 function build(h){
  const T=B.map(b=>b.slice());for(const r of two)T[r.idx]=r.outside.slice();
  for(let z=0;z<3;z++)for(let v=0;v<6;v++){const x=box[z].ins[v],row=groups[h[z]].p[v];for(const j of pencils[row])T[two[j].idx].push(x);}
  for(const b of T)b.sort((a,b)=>a-b);check(T);return T;
 }
 return {pencils:n,groups:groups.length,compatiblePairs:nb.reduce((s,a)=>s+a.length,0),hits,build};
}

function fillPencils(B,S){
 const E=Array.from({length:66},(_,i)=>i).filter(x=>!S.includes(x)),cap=B.map(b=>b.filter(x=>S.includes(x)).length);
 const empty=cap.map((k,i)=>k===6?i:-1).filter(i=>i>=0),ids=cap.map((k,i)=>k&&k<6?i:-1).filter(i=>i>=0);
 const fragments=ids.map(i=>B[i].filter(x=>!S.includes(x)).map(x=>E.indexOf(x)));
 const cand=classes(fragments,E.length).filter(c=>c.length<=13&&c.length+empty.length>=13);
 const through=ids.map(()=>[]);for(let i=0;i<cand.length;i++)for(const j of cand[i])through[j].push(i);
 const masks=cand.map(p=>p.reduce((s,j)=>s|1n<<BigInt(j),0n));
 const meet=cand.map((r,i)=>cand.map((s,j)=>{const x=masks[i]&masks[j];return !x?0:x&(x-1n)?2:1;}));
 const valid=(x,y)=>meet[x][y]===1||meet[x][y]===0&&cand[x].length<13&&cand[y].length<13;
 let nodes=0,atLeaf=0;const hits=[];
 function finish(picked){
  atLeaf++;
  const pair=Array.from({length:S.length},()=>Array(S.length).fill(-1));let edges=0;
  for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)if(meet[picked[i]][picked[j]]===0){pair[i][j]=pair[j][i]=edges++;}
  if(edges!==15*empty.length)return;
  const cliques=[],labels=[];
  function enumClique(rest,C){
    if(C.length===6){cliques.push(C.slice());const a=[];for(let i=0;i<6;i++)for(let j=0;j<i;j++)a.push(pair[C[i]][C[j]]);labels.push(a);return;}
    const need=6-C.length;
    for(let k=0;k<=rest.length-need;k++){const y=rest[k];C.push(y);enumClique(rest.slice(k+1).filter(x=>pair[y][x]>=0),C);C.pop();}
  }
  if(empty.length)enumClique(picked.map((_,i)=>i),[]);
  for(const selected of classes(labels,edges))hits.push({picked:picked.slice(),emptyGroups:selected.map(i=>cliques[i])});
 }
 function visit(left,c,picked){
  nodes++;if(picked.length===S.length){if(c.every(k=>k===0))finish(picked);return;}
  if(left.length+picked.length<S.length)return;
  const avail=ids.map(()=>[]);for(const x of left)for(const i of cand[x])avail[i].push(x);
  let row=-1,margin=Infinity;
  for(let i=0;i<c.length;i++)if(c[i]){const m=avail[i].length-c[i];if(m<0)return;if(m<margin){row=i;margin=m;}}
  if(row<0)return;
  const x=avail[row][0],nc=c.slice();for(const j of cand[x])nc[j]--;picked.push(x);
  const yes=left.filter(y=>valid(x,y)&&cand[y].every(i=>nc[i]>0));
  visit(yes,nc,picked);picked.pop();if(margin)visit(left.filter(y=>y!==x),c,picked);
 }
 visit(cand.map((_,i)=>i),ids.map(i=>cap[i]),[]);
 function build(h){const C=B.map(b=>b.filter(x=>!S.includes(x)));
  for(let t=0;t<h.picked.length;t++)for(const j of cand[h.picked[t]])C[ids[j]].push(S[t]);
  for(let t=0;t<empty.length;t++)C[empty[t]]=h.emptyGroups[t].map(j=>S[j]);for(const b of C)b.sort((a,b)=>a-b);check(C);return C;}
 return {candidates:cand.length,nodes,atLeaf,hits,build};
}
function iso(B,C){
 function graph(T){
   const adj=Array.from({length:209},()=>[]),hits=T.map(b=>T.map(c=>b.find(x=>c.includes(x))??-1)),quad=new Uint32Array(209);
   for(let i=0;i<T.length;i++){for(const x of T[i]){adj[x].push(66+i);adj[66+i].push(x);}
    for(let j=0;j<i;j++){const a=hits[i][j];if(a<0)continue;
     const cand=[];for(let k=0;k<j;k++){const b=hits[i][k],c=hits[j][k];if(b>=0&&c>=0&&b!==a&&c!==a)cand.push([k,b,c]);}
     for(let k=0;k<cand.length;k++)for(let l=k+1;l<cand.length;l++){const [r,b,c]=cand[k],[s,d,e]=cand[l],f=hits[r][s];if(b===d||c===e||f<0)continue;for(const x of [a,b,c,d,e,f,66+i,66+j,66+r,66+s])quad[x]++;}
    }}
   return {adj,colors:Array.from(quad,(n,i)=>(i<66?'p':'b')+n)};
 }
 const X=graph(B),Y=graph(C);let searches=0;
 function search(col1,col2){
  searches++;
  while(true){const dict=new Map;let id=0;
   const refine=(co,G)=>co.map((c,i)=>{const key=c+'|'+G.adj[i].map(j=>co[j]).sort().join(',');if(!dict.has(key))dict.set(key,id++);return dict.get(key);});
   const u=refine(col1,X),v=refine(col2,Y);const cell=Array.from({length:dict.size},()=>[[],[]]);for(let i=0;i<209;i++){cell[u[i]][0].push(i);cell[v[i]][1].push(i);}
   if(cell.some(([l,r])=>l.length!==r.length))return null;
   if(dict.size===209){const p=u.slice(0,66).map(x=>v.indexOf(x)), rows=new Set(C.map(b=>b.slice().sort((a,b)=>a-b).join()));
     if(p.some(x=>x>=66)||!B.every(b=>rows.has(b.map(x=>p[x]).sort((a,b)=>a-b).join())))throw Error('spurious singleton result');
     return p;
   }
   if(dict.size===new Set(col1).size){const [l,r]=cell.filter(z=>z[0].length>1).sort((x,y)=>x[0].length-y[0].length)[0];
     const a=u.slice();a[l[0]]=id;for(const y of r){const b=v.slice();b[y]=id;const p=search(a,b);if(p)return p;}return null;}
   col1=u;col2=v;
  }
 }
 const p=search(X.colors,Y.colors);return {p,searches};
}

function triples(B,begin=0,end=66){
  const incident=Array.from({length:66},()=>[]),pair=new Int16Array(66*66);
  for(let i=0;i<143;i++)for(const a of B[i]){incident[a].push(i);for(const b of B[i])pair[a*66+b]=i;}
  const profile={},examples=[];let tested=0,nodes=0,propagatedOnly=0;
  for(let a=begin;a<end;a++)for(let b=a+1;b<66;b++)for(let c=b+1;c<66;c++){
    const ab=pair[66*a+b],ac=pair[66*a+c],bc=pair[66*b+c];
    if(ab===ac)continue;
    tested++;const anchors=[a,b,c],bonds=[bc,ac,ab];
    const special=new Int8Array(66).fill(-1),cells=Array.from({length:66},()=>[]);
    for(let k=0;k<3;k++)for(const x of B[bonds[k]])if(!anchors.includes(x))special[x]=k;
    const block=[],natural=[];
    for(let k=0;k<3;k++)for(const i of incident[anchors[k]])if(i!==ab&&i!==ac&&i!==bc){
      const t=block.length;block.push(i);natural.push(k);for(const x of B[i])if(x!==anchors[k])cells[x].push(t);
    }
    const edges=Array.from({length:33},()=>[]),seeds=new Uint8Array(33).fill(7),queue=[];
    for(let x=0;x<66;x++){const C=cells[x];if(C.length===0)continue;if(special[x]>=0){if(C.length!==1)throw Error('bond through point');seeds[C[0]]=1<<special[x];queue.push(C[0]);}
      else{if(C.length!==3)throw Error('uncovered point');for(const i of C)for(const j of C)if(i!==j)edges[i].push(j);}
    }
    let found=0,initial=true;
    function dfs(colors,q){
      nodes++;while(q.length){const i=q.pop(),v=colors[i];for(const j of edges[i])if(colors[j]&v){const t=colors[j]^v;if(!t)return;colors[j]=t;if((t&(t-1))===0)q.push(j);}}
      let pick=-1;for(let i=0;i<33;i++){let v=colors[i];if((v&(v-1))===0)continue;if(pick<0||v!==7)pick=i;if(v!==7)break;}
      if(pick===-1){found++;if(initial)propagatedOnly++;
        if(colors.some((m,j)=>m!==1<<natural[j])){const changed=[];for(let j=0;j<33;j++)if(colors[j]!==1<<natural[j])changed.push([block[j],anchors[natural[j]],anchors[Math.log2(colors[j])]]);examples.push({anchor:anchors,changed});}
        return;}
      initial=false;const choices=colors[pick];for(let bit=1;bit<=4;bit*=2)if(choices&bit){const next=colors.slice();next[pick]=bit;dfs(next,[pick]);}
    }
    dfs(seeds,queue);if(!found)throw Error('original lost');profile[found]=(profile[found]??0)+1;
  }
  return {tested,nodes,propagatedOnly,profile,examples};
}

function read(path){return JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));}
function develop(base,permutations){
 const blocks=new Map;
 for(const p of permutations)for(const b of base){const r=b.map(x=>p[x]).sort((a,b)=>a-b);blocks.set(r.join(),r);}
 return [...blocks.values()];
}
function models(){
 const raw=read('historical-bases.json'),labels=Array.from({length:66},(_,i)=>i);
 const zagG=Array.from({length:13},(_,g)=>labels.map(x=>x===0?0:1+13*Math.floor((x-1)/13)+(x-1+g)%13));
 const bhrG=Array.from({length:20},(_,g)=>labels.map(x=>x<60?20*Math.floor(x/20)+10*((Math.floor((x%20)/10)+Math.floor(g/10))%2)+(x%10+g%10)%10:x<65?60+(x-60+g)%5:65));
 const out=raw.zagreb.map((z,i)=>({name:'Zagreb '+(i+1),B:develop(z,zagG),gens:[zagG[1]],weightHoles:false}));
 out.push({name:'BHR',B:develop(raw.bhr,bhrG),gens:[bhrG[1],bhrG[10]],weightHoles:true});
 for(const [name,file] of [['A4','direction-design-1.json'],['V4','klein-four-design.json']]){
  const x=read('../new-direction-designs/'+file);out.push({name,B:x.blocks,gens:x.generators,weightHoles:true});
 }
 return out;
}

const mode=process.argv[2]??'all',only=process.argv[3];
const rows=[];
for(const {name,B,gens,weightHoles} of models()){
 if(only&&only!==name)continue;check(B);
 if(mode==='anchors'||mode==='all'){
  const profile={};for(let i=0;i<143;i++){const r=resolutions(B,i),k=[r.covers.length,r.res.length].join();profile[k]=(profile[k]??0)+1;assert.equal(r.res.length,1);}
  const t=triples(B);assert.equal(t.tested,42900);assert.equal(t.propagatedOnly,42900);assert.equal(t.examples.length,0);
  rows.push({name,anchors:profile,forcedNoncollinearTriples:t.tested});
 }
 if(!weightHoles)continue;
 if(mode==='small'||mode==='all'){
  const words16=weightWords(B,16),words18=weightWords(B,18),eighteen=[];
  assert.equal(words16.length,15);assert.equal(words18.length,5);
  for(const S of words16){const {out}=holeCandidates(B,S);assert.deepEqual(out.map(g=>g.covers.length),[4,4,4,4]);}
  for(const S of words18){const r=recover18(B,S);assert.equal(r.hits.length,4);
   const maps=r.hits.map(h=>iso(r.build(h),B).p);assert.ok(maps.every(Boolean));
   eighteen.push([r.pencils,r.groups,r.compatiblePairs,r.hits.length]);
  }
  rows.push({name,uniquelyRecovered16:words16.length,eighteen});
 }
 if(mode==='all'||mode==='30'){
  const w=weightWords(B,18),summary=[];for(let j=0;j<w.length;j++)for(let i=0;i<j;i++){
   const S=[...new Set([...w[i],...w[j]])].sort((x,y)=>x-y);assert.equal(S.length,30);
   const z=fillPencils(B,S);assert.equal(z.hits.length,7);
   assert.ok(z.hits.every(h=>iso(z.build(h),B).p));summary.push([z.candidates,z.hits.length]);
  }
  rows.push({name,unionsOfTwoWeight18:summary});
 }
 for(const wt of [24,26]){
  if(mode!=='all'&&mode!==String(wt))continue;
  const words=weightWords(B,wt),orbits=wordOrbits(words,gens),profile={};let minimum=Infinity,maximum=0;
  for(const {word,size} of orbits){
   const z=fillPencils(B,word);minimum=Math.min(minimum,z.candidates);maximum=Math.max(maximum,z.candidates);
   profile[z.hits.length]=(profile[z.hits.length]??0)+size;assert.ok(z.hits.length);
   if(z.hits.length>1)for(const h of z.hits)assert.ok(iso(z.build(h),B).p);
  }
  rows.push({name,weight:wt,words:words.length,orbits:orbits.length,pencilRange:[minimum,maximum],completionProfile:profile});
 }
}
console.log(JSON.stringify(rows,null,2));
