import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {E,S7,index,normalized,tag,allSix,obstruction} from './four-terminals/exceptional_seven_route.mjs';

function flexibleNine(seed,rare,bank) {
  const base=tag(seed,rare), hist=[0,0,0,0,0]; for(const c of base)hist[c]++;
  const survivors=[];
  const e8=E[8],e9=E[9];
  let rows=0, projected=0;
  for(let r=0;r<78125;r++){
    let t=r;const w=Array(7),h=hist.slice();
    for(let j=0;j<7;j++){const c=t%5;t=Math.floor(t/5);w[j]=c;h[c]++;}
    if(h[3]+h[4]>6||[0,1,2].reduce((s,i)=>s+Math.max(0,10-h[i]),0)>8)continue;
    rows++;
    const all=e8.map(([a,b])=>b===7?w[a]:base[index(7,a,b)]);
    if(obstruction(all,8,bank))continue;
    projected++;survivors.push([r,w,h]);
  }
  let pairs=0,balanced=0,passed=0;
  const possible=[];
  for(let i=0;i<survivors.length;i++)for(let j=i;j<survivors.length;j++){
    const [x,wx,hx]=survivors[i], [y,wy,hy]=survivors[j];
    let h=hx.map((c,i)=>c+hy[i]-hist[i]);if(h[3]+h[4]>6)continue;
    const deficit=[0,1,2].reduce((s,i)=>s+Math.max(0,10-h[i]),0);if(deficit>1)continue;
    pairs++;
    for(let c=0;c<5;c++){const hh=h.slice();hh[c]++;if(hh.slice(0,3).some(x=>x<10)||hh[3]===0||hh[4]===0)continue;
      balanced++;const full=e9.map(([a,b])=>b<7?base[index(7,a,b)]:a===7?c:b===7?wx[a]:wy[a]);if(obstruction(full,9,bank))continue;
      passed++;possible.push({x,y,c,hist:hh,full:full.join('')});
    }
  }
  return {root:seed.id,rare,rows,projected,accepted:survivors.map(r=>r[0]),pairs,balanced,passed,possible};
}

function doubleMatch(s,rare,bank) {
 const base=tag(s,rare),hb=[0,0,0,0,0];for(const c of base)hb[c]++;
 if(hb[3]>1)throw Error('not a sparse root');
 const occupied=new Set;E[6].forEach(([a,b],i)=>{if(base[i]===3){occupied.add(a);occupied.add(b)}});
 const survivors=[];let raw=0;
 for(let row=0;row<15625;row++){
  let value=row;const v=[],h=[0,0,0,0,0];let red=-1,blue=-1;
  for(let i=0;i<6;i++){const c=value%5;value=Math.floor(value/5);v.push(c);h[c]++;if(c===4)red=i;if(c===3)blue=i;}
  if(h[4]!==1||h[3]>1||(!hb[3]&&h[3]!==1)||occupied.has(blue))continue;
  if([0,1,2].some(i=>hb[i]+h[i]>10))continue;
  raw++;const w=E[7].map(([a,b])=>b===6?v[a]:base[index(6,a,b)]);
  if(!obstruction(w,7,bank))survivors.push({row,v,h,red,blue});
 }
 let pairTrials=0,positivePairs=0,tripleCandidates=0,balanced=0,passed=0;const positive=[];
 const neighbours=Array.from({length:survivors.length},()=>new Map);
 for(let i=0;i<survivors.length;i++)for(let j=i+1;j<survivors.length;j++){
  const x=survivors[i],y=survivors[j];if(x.red===y.red||(x.blue>=0&&x.blue===y.blue))continue;
  const colours=[0,1,2];if(hb[3]&&x.blue<0&&y.blue<0)colours.push(3);
  for(const c of colours){const h=hb.map((v,k)=>v+x.h[k]+y.h[k]+ +(k===c));
   if(h[3]>3||h.slice(0,3).some(n=>n>10))continue;
   pairTrials++;const full=E[8].map(([a,b])=>b<6?base[index(6,a,b)]:b===6?x.v[a]:a===6?c:y.v[a]);
   if(obstruction(full,8,bank))continue;
   positivePairs++;const old=neighbours[i].get(j)??[];old.push(c);neighbours[i].set(j,old);
  }
 }
 for(let i=0;i<survivors.length;i++)for(const[j,cc]of neighbours[i])for(const[k,dd]of neighbours[i]){
  if(k<=j||!neighbours[j].has(k))continue;const x=survivors[i],y=survivors[j],z=survivors[k];
  for(const a of cc)for(const b of dd)for(const c of neighbours[j].get(k)){
   tripleCandidates++;
   if((a===3&&b===3)||(a===3&&c===3)||(b===3&&c===3))continue;
   const h=hb.map((v,j)=>v+x.h[j]+y.h[j]+z.h[j]+ +(a===j)+ +(b===j)+ +(c===j));
   if(h.join()!=='10,10,10,3,3')continue;
   balanced++;
   const full=E[9].map(([i,j])=>j<6?base[index(6,i,j)]:j===6?x.v[i]:j===7?(i===6?a:y.v[i]):i===6?b:i===7?c:z.v[i]);
   const bad=obstruction(full,9,bank);
   if(!bad){passed++;positive.push({x:x.row,y:y.row,z:z.row,a,b,c});}
  }
 }
 return {source:s.id,rare,oldBlue:hb[3],raw,rows:survivors.map(x=>x.row),pairTrials,positivePairs,tripleCandidates,balanced,passed,positive};
}
function classifySeven(models,bank) {
 const core=models.filter(r=>r.n===6&&r.tag==='K'), sheets=[],hits=[];
 const seven=new Map(models.filter(r=>r.n===7).map(r=>[r.w,r]));
 for(const s of core)for(let rare=0;rare<4;rare++) {
  const base=tag(s,rare),m=base.filter(x=>x===3).length;
  if(m>5)continue;
  const rows=[];
  for(let row=0;row<729;row++) {
   const word=E[7].map(([i,j])=>j===6?Math.floor(row/3**i)%3:base[index(6,i,j)]);
   if(obstruction(word,7,bank,false))continue;
   rows.push(row);
   let mapped=false;
   for(const p of S7){
    const cs=E[7].map(([a,b])=>word[index(7,p[a],p[b])]), model=seven.get(normalized(cs));
    if(!model)continue;
    const palette=[...new Set(cs)],marked=palette.includes(3)?palette.indexOf(3):3;
    hits.push({id:model.id,tag:model.tag,rare:marked,p,source:s.id,sourceRare:rare,row});
    mapped=true;break;
   }
   if(!mapped)throw Error('A surviving seven-site word was not explicitly relabelled');
  }
  sheets.push([s.id,rare,m,rows]);
 }
 return {sheets,hits};
}
function auditTerminals(models,reports) {
 const bank=allSix(models.filter(r=>r.n===6&&r.tag==='K')), finals=[];
for(const z of reports){const s=models.find(r=>r.id===z.root), base=tag(s,z.rare),hb=[0,0,0,0,0];
for(const c of base)hb[c]++;const rows=z.accepted.map(row=>{const w=Array.from({length:7},(_,j)=>Math.floor(row/5**j)%5),h=hb.slice();for(const c of w)h[c]++;return [row,w,h]});let count=0;
for(let i=0;i<rows.length;i++)for(let j=i;j<rows.length;j++){const[x,wx,hx]=rows[i],[y,wy,hy]=rows[j],h=hx.map((t,k)=>t+hy[k]-hb[k]);if(h[3]+h[4]>6)continue;if([0,1,2].reduce((d,u)=>d+Math.max(0,10-h[u]),0)>1)continue;for(let c=0;c<5;c++){const hh=h.slice();hh[c]++;if(hh.slice(0,3).some(n=>n<10)||!hh[3]||!hh[4])continue;const full=E[9].map(([a,b])=>b<7?base[index(7,a,b)]:a===7?c:b===7?wx[a]:wy[a]),witness=obstruction(full,9,bank);if(!witness)throw Error('remaining terminal');count++;finals.push({id:s.id,rare:z.rare,x,y,c,word:full.join(''),witness})}}if(count!==z.balanced)throw Error('candidate count mismatch');}return finals;
}
const [file,out]=process.argv.slice(2);
if(!file||!out)throw Error('usage: node universal_nine.mjs models.tsv output.json');
const sha=s=>createHash('sha256').update(s).digest('hex');
const data=fs.readFileSync(file), catalogue_sha256=sha(data);
if(catalogue_sha256!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const models=data.toString('utf8').trim().split(/\r?\n/).map(l=>{let[id,tag,n,w]=l.split(' ');return{id:+id,tag,n:+n,w}});
const core=models.filter(r=>r.n===6&&r.tag==='K'),bank=allSix(core);
if(core.length!==111)throw Error('missing six-site roots');
const {sheets,hits}=classifySeven(models,bank);
const roles=[...new Set(hits.map(r=>r.id+'/'+r.rare))].sort();
const survivors=roles.map(z=>{const [id,c]=z.split('/').map(Number);return flexibleNine(models.find(r=>r.id===id),c,bank)});
const doubles=[];
for(const s of core)for(let c=0;c<4;c++)if([...s.w].filter(x=>+x===c).length<=1)doubles.push(doubleMatch(s,c,bank));
if(survivors.some(r=>r.passed)||doubles.some(r=>r.passed))throw Error('surviving counterexample');
const result={catalogue_sha256,nonmatching_seeds:sheets,relabellings:hits,unary_and_pair_counts:survivors,
 balanced_terminals:auditTerminals(models,survivors),double_matching:doubles};
const payload=JSON.stringify(result)+'\n';
if(sha(payload)!=='847cb1ef9d9997d5b716bf545b1e3e3d466684508d49eacafd07b663f7cc6282')throw Error('universal replay digest mismatch');
fs.writeFileSync(out,payload);console.log(sha(payload),out);
