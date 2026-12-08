// Produce an injective site/hue map for every surviving negative chart in both stages.
import {readFileSync} from 'node:fs';
function vertices(n){return Array.from({length:n},(_,i)=>i);}
function permutations(a){return a.length?a.flatMap((v,i)=>permutations(a.filter((_,j)=>j!==i)).map(t=>[v,...t])):[[]];}
function subsets(n,k){const a=[];for(let mask=0;mask<2**n;mask++){const s=vertices(n).filter(i=>(mask>>i&1)===1);if(s.length===k)a.push(s);}return a;}
function edge(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
function slots(n,s){return s.flatMap((v,i)=>s.slice(i+1).map(w=>edge(n,v,w)));}
function relabel(w,p){const image=[-1,-1,-1,-1,-1];let next=0,hash=0;for(const e of p){let v=+w[e];if(image[v]<0)image[v]=next++;hash=5*hash+image[v];}return [hash,image,next];}
function extend(base,stars,join){let m=6,n=m+stars.length;const w=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const c=j<m?+base[edge(m,i,j)]:i<m?Math.floor(stars[j-m]/5**i)%5:+join[edge(n-m,i-m,j-m)];w.push(c);}return w.join('');}
function scanReference(bases,table){const n=table.n,perms=permutations(vertices(6)),roots=new Map(bases.map((w,r)=>[relabel(w,slots(6,vertices(6)))[0],r])),groups=subsets(n,6).map(a=>[vertices(n).filter(x=>!a.includes(x)),perms.map(p=>p.map(i=>a[i])).map(s=>[s,slots(n,s)])]);
  const sparse=subsets(n,7).map(a=>slots(n,a)),banks=bases.map(()=>new Set);let admissible=0;
  for(const w of table.patterns){const k=Math.max(...w)+1;if(k!==5)continue;const freq=[0,0,0,0,0];for(const c of w)freq[c]++;if(freq.some(x=>x>13)||sparse.some(p=>p.reduce((mask,e)=>mask|(1<<w[e]),0)!==31))continue;
    admissible++;for(const [rest,orders] of groups)for(const [s,p] of orders){const r=roots.get(relabel(w,p)[0]);if(r===undefined)continue;const map=[-1,-1,-1,-1,-1],base=bases[r];p.forEach((h,i)=>{map[w[h]]=+base[i]});const unset=vertices(5).filter(x=>map[x]<0),free=vertices(5).filter(x=>!map.includes(x));
      for(const inj of permutations(free)){unset.forEach((x,j)=>{map[x]=inj[j]});const rows=rest.map(v=>[s.reduceRight((a,pin)=>5*a+map[w[edge(n,pin,v)]],0),v]).sort((a,b)=>a[0]-b[0]);if(new Set(rows.map(x=>x[0])).size!==rows.length)continue;
        const color=rows.flatMap((x,i)=>rows.slice(i+1).map(y=>map[w[edge(n,x[1],y[1])]])).join('');banks[r].add(rows.map(a=>a[0]).join('.')+':'+color);}
    }
  }return {admissible,banks:banks.map(s=>[...s].sort())};}
function numericKey(word,edges,map){map.fill(-1);let next=0,key=0;for(const ix of edges){const c=+word[ix];if(map[c]<0)map[c]=next++;key=5*key+map[c];}return key;}
function sixUpperStars(bank){const map=new Int8Array(5),levels=[4,5],basis={4:bank.five,5:bank.six},dict={};
  const prefix=(n,s)=>s.flatMap((v,j)=>s.slice(0,j).map(w=>edge(n,v,w)));
  for(const m of levels){const d=new Set(),parts=permutations(vertices(m+1)).map(s=>prefix(m+1,s));for(const word of basis[m])for(const p of parts)d.add(numericKey(word,p,map));dict[m]=d;}
  const allCuts=levels.flatMap(m=>subsets(6,m).map(pins=>({m,pins,old:prefix(6,pins),pro:Array.from({length:15625},(_,s)=>pins.reduceRight((z,a)=>5*z+Math.floor(s/5**a)%5,0))})));
  return bank.six.map((word,r)=>{const groups=allCuts.map(c=>{const [hash,image,used]=relabel(word,c.old),length=5**c.m,test=new Uint8Array(length);for(let s=0;s<length;s++){let f=image.slice(),v=s,q=used,h=hash;for(let j=0;j<c.m;j++,v=Math.floor(v/5)){const x=v%5;if(f[x]<0)f[x]=q++;h=5*h+f[x];}test[s]=+(c.m===5&&q===5||dict[c.m].has(h));}return [c.pro,test];});
    const base=[0,0,0,0,0];for(const c of word)base[+c]++;const kept=[];for(let s=0;s<15625;s++){if(!groups.every(([pro,test])=>test[pro[s]]))continue;const freq=base.slice();let x=s;for(let j=0;j<6;j++,x=Math.floor(x/5))freq[x%5]++;if(freq.every(z=>z>0&&z<=13))kept.push(s);}return kept;});}
function findSixWitness(cases,table){const n=6,m=cases[0].n,local=subsets(m,n).map(v=>slots(m,v)),ps=permutations(vertices(n)).map(v=>slots(n,v)),map=new Int8Array(5),needed=new Set();
 const keys=cases.map(c=>local.map(p=>{const x=numericKey(c.word,p,map);needed.add(x);return x;})),known=new Set;for(const w of table.patterns){if(Math.max(...w)>4)continue;for(const p of ps){const x=numericKey(w,p,map);if(needed.has(x))known.add(x);}}
 const cache=new Map(),word=k=>{const t=Array(15);for(let i=14;i>=0;i--){t[i]=k%5;k=Math.floor(k/5);}return t;};
 function orbit(h){if(cache.has(h))return cache.get(h);const w=word(h),values=ps.map(p=>numericKey(w,p,map)),k=Math.min(...values);for(const x of values)if(needed.has(x))cache.set(x,k);return k;}
 const opt=keys.map(v=>[...new Set(v.filter(x=>!known.has(x)).map(orbit))]),freq=new Map,remaining=[];
 opt.forEach((arr,i)=>{if(!arr.length)remaining.push(cases[i]);for(const k of arr){if(!freq.has(k))freq.set(k,new Set);freq.get(k).add(i);}});
 const active=new Set(opt.flatMap((t,i)=>t.length?[i]:[])),winners=[];
 while(active.size){let best=-1,q=0;for(const [k,group] of freq)if(group.size>q||group.size===q&&q&&k<best){q=group.size;best=k;}if(!q)throw Error('incomplete greedy cover');const hits=[...freq.get(best)];winners.push(word(best).join(''));for(const i of hits){active.delete(i);for(const k of opt[i])freq.get(k).delete(i);}}
 return {winners,remaining};}function pairObstructions(bank,single,pairs){const map=new Int8Array(5),sum=Array(8).fill(0),rejected=[],keptCodes=[];const sixPerm=permutations(vertices(6)),ordered6=sixPerm.map(p=>slots(6,p)),lookup6=new Map(),five=new Set(),all5=permutations(vertices(5)).map(p=>slots(5,p));
 for(const w of bank.five)for(const p of all5)five.add(numericKey(w,p,map));
 for(const [r,w] of bank.six.entries())for(const [i,p] of ordered6.entries()){const h=numericKey(w,p,map);if(!lookup6.has(h)){const inverse=vertices(6).map(x=>sixPerm[i].indexOf(x));lookup6.set(h,{r,inverse});}}
 const starsets=single.map(a=>new Set(a.map(t=>parseInt(t)))),local5=subsets(8,5).map(a=>slots(8,a)),local6=subsets(8,6).map(v=>[v,slots(8,v),vertices(8).filter(x=>!v.includes(x))]),local7=subsets(8,7).map(a=>slots(8,a));
 let carry=0;for(const [r,row] of single.entries()){const ss=row.map(x=>parseInt(x)).sort((a,b)=>a-b),known=new Set(pairs[r]);for(let ai=0;ai<ss.length;ai++)for(let bi=ai+1;bi<ss.length;bi++)for(let j=0;j<5;j++){
   const x=ss[ai],y=ss[bi],code=x+'.'+y+':'+j,w=extend(bank.six[r],[x,y],String(j));sum[0]++;const f=[0,0,0,0,0];for(const c of w)f[+c]++;if(f.some(q=>q>13)){sum[1]++;continue;}
   if(local7.some(p=>p.reduce((m,e)=>m|(1<<+w[e]),0)!==31)){sum[2]++;continue;}
   if(local5.some(p=>!five.has(numericKey(w,p,map)))){sum[3]++;continue;}
   let why=0;for(const [v,p,other] of local6){const used=p.reduce((m,e)=>m|(1<<+w[e]),0);if(used===31)continue;
     const entry=lookup6.get(numericKey(w,p,map));if(!entry){why=4;break;}
     const order=entry.inverse.map(i=>v[i]),old=slots(8,order),base=bank.six[entry.r],hues=[-1,-1,-1,-1,-1];
     old.forEach((ix,i)=>{hues[+w[ix]]=+base[i]});const free=vertices(5).filter(i=>!hues.includes(i));let k=0;for(let c=0;c<5;c++)if(hues[c]<0)hues[c]=free[k++];
     if(other.some(z=>!starsets[entry.r].has(order.reduceRight((h,pin)=>5*h+hues[+w[edge(8,pin,z)]],0)))){why=5;break;}
   }if(why){sum[why]++;continue;}if(known.has(code)){sum[6]++;keptCodes.push([r,code]);continue;}sum[7]++;rejected.push({n:8,id:r+':'+code,word:w});
 }}return {sum,rejected,keptCodes};}function subwordMaps(cases,words){const map=new Int8Array(5),perms=permutations(vertices(6)),orders=perms.map(p=>slots(6,p)),direct=new Map(),outcomes={};
 for(let i=0;i<words.length;i++)if(words[i].length!==15)direct.set(words[i],i);const cuts={};for(const n of [7,8])cuts[n]=subsets(n,6).map(v=>({v,e:slots(n,v)}));const needed=new Set();for(const c of cases)for(const cut of cuts[c.n])needed.add(numericKey(c.word,cut.e,map));const index=new Map();
 for(const [i,w] of words.entries()){if(w.length!==15)continue;for(let q=0;q<orders.length;q++){const h=numericKey(w,orders[q],map);if(needed.has(h)&&!index.has(h))index.set(h,i*720+q);}}
 const entries=[];for(const c of cases){let record;for(const cut of cuts[c.n]){const code=index.get(numericKey(c.word,cut.e,map));if(code===undefined)continue;
   const i=Math.floor(code/720),order=perms[code%720],s=vertices(6).map(x=>cut.v[order.indexOf(x)]),w=words[i],h=[-1,-1,-1,-1,-1];for(const [j,e] of slots(c.n,s).entries()){const pin=+w[j],label=+c.word[e];if(h[pin]>=0&&h[pin]!==label)throw Error('edge mismatch');h[pin]=label;}
   if(h.includes(-1)||new Set(h).size!==5)throw Error('incomplete colour lift');
   record=[i,s,h];break;}
   if(!record){const i=direct.get(c.word);if(i===undefined)throw Error('uncovered chart '+c.id);record=[i,vertices(c.n),vertices(5)];}
   const [i,s,h]=record;const length=words[i].length;const witness=slots(c.n,s).map(e=>+c.word[e]).join(''),transported=[...words[i]].map(v=>h[+v]).join('');if(witness!==transported||length!==witness.length)throw Error('incorrect physical restriction');
   const tag=c.n+':'+s.length;outcomes[tag]=(outcomes[tag]||0)+1;
   entries.push([c.id,i,s.reduceRight((j,v)=>16*j+v,0),h.reduceRight((j,v)=>8*j+v,0)].map((x,k)=>k?x.toString(36):x).join('/'));
 }return {outcomes,entries};}

const [bp,rp,sp,pp]=process.argv.slice(2),bank=JSON.parse(readFileSync(bp)),targets=readFileSync(rp,'utf8').trim().split('\n').map(x=>JSON.parse(x)),single=targets.find(r=>r.order===7).banks,pair=targets.find(r=>r.order===8).banks,words=[...new Set([sp,pp].flatMap(path=>readFileSync(path,'utf8').trim().split('\n')))];const cases=[];sixUpperStars(bank).forEach((vs,r)=>{const keep=new Set(single[r].map(x=>parseInt(x)));for(const s of vs)if(!keep.has(s))cases.push({n:7,id:r+':'+s,word:extend(bank.six[r],[s],'')});});cases.push(...pairObstructions(bank,single,pair).rejected);const proof=subwordMaps(cases,words);console.error(JSON.stringify(proof.outcomes));for(const l of proof.entries)console.log(l);
