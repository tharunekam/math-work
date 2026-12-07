import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

function auditSharp(raw,data,anchors) {
  const assert=(p,n)=>{if(!p)throw Error(n)};
  const rows=raw.trim().split('\n').map(line=>{const [si,flag,sn,word]=line.trim().split(/\s+/);return {id:+si,flag,n:+sn,w:[...word].map(Number)}});
  const hist=xs=>[0,1,2,3,4].map(c=>xs.filter(x=>x===c).length);
  const digs=(k,n)=>Array.from({length:n},(_,i)=>Math.floor(k/5**i)%5);
  const at=(n,u,v)=>{let [a,b]=u<v?[u,v]:[v,u];return b-a-1+a*(2*n-a-1)/2};
  function word(n, read) {const xs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)xs.push(read(i,j));return xs;}
  function base(id,col) {const q=rows[id],m=[];return q.w.map(x=>{if(x===col)return 3;if(!m.includes(x))m.push(x);return m.indexOf(x)})}
  function extend(id,col,spokes,tail) {const old=base(id,col),n=rows[id].n,stars=spokes.map(s=>digs(s,n));return word(n+stars.length,(i,j)=>j<n?old[at(n,i,j)]:i<n?stars[j-n][i]:tail[at(stars.length,i-n,j-n)])}
  const reach=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  const setEq=(a,b,label)=>{const a1=new Set(a),b1=new Set(b);assert(a1.size===a.length&&b1.size===b.length,label+' duplicate');assert(a1.size===b1.size&&[...a1].every(x=>b1.has(x)),label)};
  const counts={marks:0,guards:0,masks:0,projectedRows:0,acceptedHigh:0,acceptedPartner:0,acceptedMatching:0,blockedBySource:0,blockedByCircles:0,highEscape:0,partnerWords:0,matchingEscape:0,matchingPartners:0,matchingTriangles:0};
  const marked=[];
  for(const q of rows.filter(x=>x.n===7&&x.flag==='K'))for(let c=0;c<4;c++){
    const seen=new Set;let k=0;
    word(7,(i,j)=>{if(q.w[at(7,i,j)]===c){k++;seen.add(i);seen.add(j)}});
    if(k<6&&seen.size<7)marked.push(q.id+'/'+c);
  }
  setEq(marked,data.marked.map(p=>p.join('/')),'marked eligibility');
  const sym=data.mark_symmetry,qs=rows[sym.id];assert(reach(qs.w,word(7,(i,j)=>sym.palette[qs.w[at(7,sym.sites[i],sym.sites[j])]])),'marked symmetry');
  const chosen=marked.filter(x=>x!=='5493/3');setEq(chosen,data.high_masks.map(o=>o.id+'/'+o.rare),'reduced orbit');counts.marks=marked.length;
  const pairs=[];
  for (const q of rows.filter(x=>x.n===6&&x.flag==='K')) for(let col=0;col<4;col++) {
    if(q.w.filter(c=>c===col).length<=1) pairs.push(q.id+'/'+col);
  }
  setEq(pairs,data.double_roots.map(o=>o.id+'/'+o.rare),'complete two-matching eligibility');counts.matchingRoots=pairs.length;
  function block(w,n,why) {
    if(Array.isArray(why)) {
      const [id,sites,hues]=why,q=rows[id];
      assert(q.flag==='F'&&q.n===sites.length&&new Set(sites).size===q.n&&new Set(hues).size===4&&hues.length===4,'signed chart type');
      assert(sites.every(x=>x>=0&&x<n)&&hues.every(c=>c>=0&&c<5),'signed chart range');
      assert(reach(q.w.map(c=>hues[c]),word(q.n,(i,j)=>w[at(n,sites[i],sites[j])])),'signed edge equality');
      counts.blockedBySource++;
    }else{
      const {kind,centres:[u,v],sites,colours:[a,b]}=why;
      assert(kind==='circles'&&sites.length===3&&new Set([u,v,...sites]).size===5,'circle sites');
      assert(sites.every(i=>w[at(n,u,i)]===a&&w[at(n,v,i)]===b),'circle equalities');counts.blockedByCircles++;
    }
  }
  const comb=(x,y)=>x.map((a,i)=>a+y[i]),gap=x=>x.slice(0,3).reduce((a,b)=>a+Math.max(0,10-b),0);
  for(const [kind,grp]of [data.high_masks,data.partners,data.double_roots].entries())for(const g of grp){
    const n=rows[g.id].n,old=base(g.id,g.rare),p=hist(old),high=hist(digs(g.high??0,n)),snapshot=comb(p,high), W=g.weight??[0,0,0],level=g.level??0;
    const predicted=[];const validMask=new Set();
    for(const [raw,id,sites,forward,howMany,feasible]of g.masks){
      const mask=kind===2?1<<raw:raw;
      assert(!validMask.has(mask),'duplicate projection mask');validMask.add(mask);
      const q=rows[id],entry=anchors[id],expected=Array.from({length:n},(_,i)=>i).filter(i=>!(mask>>i&1));
      assert(new Set(sites).size===sites.length&&reach([...sites].sort((a,b)=>a-b),expected),'mask complement');
      assert(q.n===sites.length&&entry.words.length===howMany&&new Set(forward).size===4,'anchor type');
      assert(reach(q.w,word(q.n,(i,j)=>forward[old[at(n,sites[i],sites[j])]])),'anchor geometry');
      let local=new Set;
      for(const spoke of entry.words){
        assert(spoke.length===q.n,'length of anchor row');
        const restored=Array(n).fill(4);sites.forEach((i,k)=>{restored[i]=forward.indexOf(Number(spoke[k]));assert(restored[i]>=0,'projection palette')});
        const val=restored.reduceRight((s,c)=>s*5+c,0),s=hist(restored),seen=comb(p,s);counts.projectedRows++;
        for(let c=0;c<(kind===1?5:1);c++){
          const total=comb(snapshot,comb(s,hist([c])));
          const compatible=restored.every((v,i)=>v!==3||restored.every((_,j)=>i===j||old[at(n,i,j)]!==3));
          const yes=kind===0?seen[3]+seen[4]<=6&&gap(seen)<=8&&W.reduce((a,b,i)=>a+b*s[i],0)>=level:
            kind===1?Math.min(...total.slice(0,3))>=10&&Math.min(...total.slice(3))>0:
            s[4]===1&&s[3]<=1&&(p[3]>0||s[3]===1)&&Math.max(...seen.slice(0,3))<=10&&compatible;
          if(yes){predicted.push(val+'/'+c);local.add(val)}
        }
      }
      assert(local.size===feasible,'row mask survivors');counts.masks++;
    }
    for(let m=0;m<1<<n;m++){
      const red=Array.from({length:n},(_,i)=>m>>i&1).reduce((x,y)=>x+y),white=n-red;
      const active=kind===0?p[3]+p[4]+red<=6&&level<=white*Math.max(...W):kind===1?snapshot[3]+snapshot[4]+red<=6&&gap(snapshot)<=white+1:red===1;
      if(active)assert(validMask.has(m),'active mask missing');counts.guards++;
    }
    const expected=kind===1?g.credible.flatMap(([s,h])=>h.map(c=>s+'/'+c)):g.credible.map(k=>k+'/0');
    setEq(predicted,expected,'reconstructed projection outcomes');
    counts[['acceptedHigh','acceptedPartner','acceptedMatching'][kind]]+=predicted.length;
    if(kind===0){
      const discarded=data.high_obstructions.filter(t=>t[0]===g.id&&t[1]===g.rare).map(t=>t[2]);
      setEq(g.credible,[...g.prior,...discarded],'high split');
      const partner=data.partners.filter(t=>t.id===g.id&&t.rare===g.rare).map(t=>t.high);
      setEq(g.prior,partner,'partner binding');
    }
    if(kind===1){const finals=data.final_words.filter(t=>t[0]===g.id&&t[1]===g.rare&&t[2]===g.high).map(t=>t[3]+'/'+t[4]);setEq(expected,finals,'nine-word coverage')}
    if(kind===2){
      const discarded=data.double_obstructions.filter(t=>t[0]===g.id&&t[1]===g.rare).map(t=>t[2]);setEq(g.credible,[...g.kept,...discarded],'matching split');
    }
  }
  for(const [items,kind]of [[data.high_obstructions,'highEscape'],[data.double_obstructions,'matchingEscape']])for(const [id,col,s,printed,why]of items){
    const w=extend(id,col,[s],[]);assert(w.join('')===printed,'stored spoke');block(w,rows[id].n+1,why);counts[kind]++;
  }
  for(const [id,col,x,y,t,printed,why]of data.final_words){
    const w=extend(id,col,[x,y],[t]);assert(w.join('')===printed,'stored full word');block(w,9,why);counts.partnerWords++;
  }
  const forbidden=new Set;
  for(const [id,col,x,y,t,why]of data.double_pair_cover){
    const key=[id,col,x,y,t].join('/');assert(!forbidden.has(key),'duplicate obstruction');forbidden.add(key);
    block(extend(id,col,[x,y],[t]),8,why);counts.matchingPartners++;
  }
  const checksum=new Map(data.double_balanced.map(t=>[t.slice(0,-1).join('/'),t.at(-1)]));assert(checksum.size===data.double_balanced.length,'duplicate candidate');
  const used=new Set,matched=new Set;
  for(const g of data.double_roots){
    const v=[...g.kept].sort((x,y)=>x-y).map(s=>({s,h:hist(digs(s,6)),p:digs(s,6).indexOf(4),b:digs(s,6).indexOf(3)}));
    const old=hist(base(g.id,g.rare));
    for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)for(let k=j+1;k<v.length;k++){
      const t=[v[i],v[j],v[k]],reds=t.map(o=>o.p),blues=t.map(o=>o.b).filter(b=>b>=0);
      if(new Set(reds).size!==3||new Set(blues).size!==blues.length)continue;
      const want=[10,10,10,3,3].map((m,h)=>m-old[h]-t.reduce((a,b)=>a+b.h[h],0));
      if(want[4]!==0||want.some(x=>x<0))continue;
      for(let s=0;s<64;s++){
        const tail=[s%4,Math.floor(s/4)%4,Math.floor(s/16)],edges=[[0,1],[0,2],[1,2]],visited=new Set;
        if(!reach(hist(tail),want))continue;
        const ok=tail.every((c,index)=>c!==3||edges[index].every(a=>{if(t[a].b!==-1||visited.has(a))return false;visited.add(a);return true}));
        if(!ok)continue;
        const key=[g.id,g.rare,...t.map(x=>x.s),...tail].join('/'),witness=checksum.get(key);
        const options=edges.map(([a,b],i)=>[g.id,g.rare,t[a].s,t[b].s,tail[i]].join('/'));
        assert(typeof witness==='string'&&options.includes(witness)&&forbidden.has(witness),'triangle coverage');
        used.add(witness);matched.add(key);counts.matchingTriangles++;
      }
    }
  }
  assert(matched.size===checksum.size&&used.size===forbidden.size,'complete hitting set');
  assert(counts.blockedBySource+counts.blockedByCircles===1601&&counts.matchingTriangles===1928,'expected corpus');
  return counts;
}

const here=dirname(fileURLToPath(import.meta.url));
function read(path,expected){const raw=readFileSync(path);const digest=createHash('sha256').update(raw).digest('hex');if(digest!==expected)throw Error('Input digest mismatch at '+path);return raw.toString('utf8');}
const catalogue=read(process.argv[2]??resolve(here,'../../../models.tsv'),'896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e');
const data=JSON.parse(read(resolve(here,'data.json'),'310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c'));
const supplement=JSON.parse(read(resolve(here,'supplement-manifest.json'),'a0ce6e20292cfeede454918d117355e728567f9e0a0fd988dac990db30591679'));
const hashes={"3":"734965ba5d5a1a85a5ad32f9b9164721d014cfaa7f408fdf0088d2f8dc5d5e94","4":"8dfb3cf78a09bf37f149e1dbf7501a37ca29924c2bf96a90b2b74bf801d51922","5":"f70652e87397a88640942c3e4119de98de6327add3f04ae2de95465d10adcba9","6":"bbadab2d7da3583e6665616dbda7f4d2a50b702d5a62c2453cf1c8f6c8974110","7":"91a5428303395a36e0e37ccd483136063a332c13ff0391dfd274325973936449","8":"a0bb963f90449885e87355c2d0782669d0f34f9e600b7f2bba0371b9e5b00eb8"};
const tables={};
for(const [n,digest] of Object.entries(hashes)) Object.assign(tables,JSON.parse(read(resolve(here,'../../four-colour-amalgamation/anchors/level'+n+'.json'),digest)));
for(const page of supplement.pages)Object.assign(tables,JSON.parse(read(resolve(here,page.name),page.sha256)));
console.log(JSON.stringify(auditSharp(catalogue,data,tables),null,2));
