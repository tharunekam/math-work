// From this packet directory run: node verify-six-pin-packet.mjs
// All positive banks, signed identities, and geometric subword lifts are local immutable files.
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
 }}return {sum,rejected,keptCodes};}function graphBound(bases,stars,pairs){const by=[],total=[0,0,0,0,0,0],light=[0,0,0,0,0,0],witness=[];for(let r=0;r<bases.length;r++){const ss=stars[r].map(z=>parseInt(z)).sort((a,b)=>a-b),edges=new Set(pairs[r].map(z=>z.split(':')[0])),count=[0,0,0,0,0,0],colors=new Map(ss.map(x=>{let t=x,f=[0,0,0,0,0];for(let j=0;j<6;j++,t=Math.floor(t/5))f[t%5]++;return [x,f];}));let base=[0,0,0,0,0];for(const c of bases[r])base[+c]++;function rec(a,p,f){const k=a.length;count[k]++;total[k]++;if(f.every(x=>x<14)){light[k]++;if(k===5)witness.push([r,a]);}if(k===5)return;for(let j=p;j<ss.length;j++){let x=ss[j];if(a.every(z=>edges.has(z+'.'+x)))rec([...a,x],j+1,f.map((t,i)=>t+colors.get(x)[i]));}}rec([],0,base);by.push(count);}return {total,light,witness,by};}function checkFinal(bases,pairRows,candidates){const vv=vertices(5),ee=slots(5,vv),subs=subsets(11,7).map(a=>slots(11,a)),counts={raw:0,heavy:0,sparse:0,other:0},rest=[];for(const [r,ss] of candidates){const banks=new Map();for(const line of pairRows[r]){const [k,v]=line.split(':');if(!banks.has(k))banks.set(k,[]);banks.get(k).push(v);}const options=vv.flatMap((x,i)=>vv.slice(i+1).map(y=>banks.get(ss[x]+'.'+ss[y])));function fill(cs){if(cs.length<10){for(const c of options[cs.length])fill(cs+c);return;}counts.raw++;const w=extend(bases[r],ss,cs);const f=[0,0,0,0,0];for(const c of w)f[+c]++;if(f.some(x=>x>13)){counts.heavy++;return;}if(subs.some(p=>p.reduce((m,e)=>m|1<<+w[e],0)!==31)){counts.sparse++;return;}counts.other++;rest.push([r,ss,cs]);}fill('');}return {counts,rest};}function validateCubicCertificate(cert) {
  const poly=(terms=[])=>new Map(terms), primes=[2,3,5,7,11];
  const n=(1+Math.sqrt(1+8*cert.word.length))/2,k=1+Math.max(...[...cert.word].map(Number));
  function plus(a,b){const p=new Map(a);for(const [idx,q] of b){const z=(p.get(idx)||0n)+q;if(z)p.set(idx,z);else p.delete(idx);}return p;}
  function scale(p,q){return new Map([...p].map(([idx,c])=>[idx,c*q]));}
  function prod(a,b){let p=poly();for(const [i,x] of a)for(const [j,y] of b){const v=(p.get(i+j)||0n)+x*y;if(v)p.set(i+j,v);else p.delete(i+j);}return p;}
  const one=poly([[0,1n]]);const vars=Array.from({length:k},(_,j)=>poly([[16**j,1n]]));
  if(BigInt(cert.scale)===0n||cert.factors.some(([a,b])=>a>=k||b>k||b===a+1))throw Error("invalid factors");
  let L=scale(one,BigInt(cert.scale));for(const [a,b] of cert.factors)L=prod(L,b?plus(vars[a],scale(vars[b-1],-1n)):vars[a]);
  const raw=(a,b)=>{if(a===b)return poly();if(a>b)[a,b]=[b,a];return vars[+cert.word[a*(2*n-1-a)/2+b-a-1]];};
  const detPerms=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[2,1,0,-1],[0,2,1,-1],[1,0,2,-1]];
  let R=poly();for(let [bits,m,c] of cert.terms){
    const ids=Array.from({length:7},()=>{const v=bits%16;bits=Math.floor(bits/16);return v;});
    if(ids.some(i=>i>=n))throw Error("minor outside chart");
    const [o,r1,r2,r3,c1,c2,c3]=ids;
    const A=[r1,r2,r3].map(r=>[c1,c2,c3].map(col=>plus(plus(raw(o,r),raw(o,col)),scale(raw(r,col),-1n))));
    let det=poly();for(const [i,j,k,sign] of detPerms)det=plus(det,scale(prod(A[0][i],prod(A[1][j],A[2][k])),BigInt(sign)));
    let mon=one;for(let v=0;v<k;v++)while(m%primes[v]===0){m/=primes[v];mon=prod(mon,vars[v]);}
    if(m!==1)throw Error("foreign coefficient monomial");R=plus(R,scale(prod(mon,det),BigInt(c)));
  }
  if(plus(L,scale(R,-1n)).size!==0)throw Error("nonzero residual on "+cert.word);
}
function signedLine(p){const b=z=>BigInt(z).toString(36);return [p.word,b(p.scale),p.factors.map(([i,j])=>b(i*8+j)).join('.'),p.terms.map(([bits,m,c])=>[b(bits),b(m),b(c)].join('/')).join(',')].join(':');}
function readLine(line){const z=s=>{const neg=s.startsWith('-');if(neg)s=s.slice(1);if(!/^[0-9a-z]+$/.test(s))throw Error('invalid base36');let x=0n;for(const c of s)x=36n*x+BigInt(parseInt(c,36));return neg?-x:x;};const [word,k,fs,ss]=line.split(':');const factors=fs.split('.').map(s=>{const v=Number(z(s));return [Math.floor(v/8),v%8];});return {word,degree:factors.length,scale:z(k).toString(),factors,terms:ss.split(',').map(t=>{const [a,m,c]=t.split('/').map(z);return [Number(a),Number(m),c.toString()];})};}
function checkPhysicalMaps(cases,words,entries){const slotsBy=(n,s)=>s.flatMap((a,i)=>s.slice(i+1).map(b=>edge(n,a,b))),checked={};if(cases.length!==entries.length)throw Error('map count');for(let j=0;j<cases.length;j++){const c=cases[j],[id,index,sp,cp]=entries[j].split('/'),w=words[parseInt(index,36)],n=(1+Math.sqrt(1+8*w.length))/2,number=(v,k,b)=>Array.from({length:k},(_,i)=>Math.floor(v/b**i)%b),s=number(parseInt(sp,36),n,16),h=number(parseInt(cp,36),5,8);if(id!==c.id||new Set(s).size!==n||s.some(x=>x>=c.n)||new Set(h).size!==5||h.some(x=>x>=5))throw Error('not an injection '+c.id);
 const image=slotsBy(c.n,s).map(e=>+c.word[e]).join(''),inside=[...w].map(x=>h[+x]).join('');if(image!==inside)throw Error('edge mismatch '+c.id);const key=c.n+'/'+n;checked[key]=(checked[key]||0)+1;}return checked;}
function replay(bank,tables,corpora,words,maps){const single=tables.map(x=>x.stars.map(s=>s+':')),pair=tables.map(x=>x.pairs.map(([a,b,c])=>a+'.'+b+':'+c));if(bank.six.join()!==tables.map(x=>x.base).join())throw Error('bank order');const sources=new Set,degree={},terms={};for(const [typ,rows] of corpora){for(const c of rows){validateCubicCertificate(c);sources.add(c.word);const k=typ+'-degree-'+c.factors.length;degree[k]=(degree[k]||0)+1;terms[k]=(terms[k]||0)+c.terms.length;}}
 if(sources.size!==words.length||words.some(w=>!sources.has(w)))throw Error('uncertified source word');let singles=sixUpperStars(bank),many=0,cases=[];for(const [r,stars] of singles.entries()){let allowed=new Set(single[r].map(z=>parseInt(z)));for(const s of stars){many++;if(!allowed.has(s))cases.push({n:7,id:r+':'+s,word:extend(bank.six[r],[s],'')});}}
 const joined=pairObstructions(bank,single,pair),stage1=cases.length;cases.push(...joined.rejected);const images=checkPhysicalMaps(cases,words,maps);
 const g=graphBound(bank.six,single,pair),f=checkFinal(bank.six,pair,g.witness);if(f.counts.raw!==180||f.counts.heavy!==180)throw Error('not all clique completions heavy');return {source_words:sources.size,certificate_counts:degree,determinant_terms:terms,seventh_stars_after_local_tests:many,single_obstructions:stage1,pair_dispositions:joined.sum,explicit_maps:images,cliques:g.total,completed:f.counts};}
const txt=p=>readFileSync(new URL(p,import.meta.url),'utf8'),lines=p=>txt(p).trim().split('\n').filter(Boolean),json=p=>JSON.parse(txt(p));const sources=[...new Set(['six-pin-single-target-words.txt','six-pin-pair-target-words.txt'].flatMap(lines))];const corpora=[['single',[1,2,3,4].map(i=>'six-pin-grams/single-cubic-'+i+'.gram').concat('six-pin-grams/single-quartic-1.gram','six-pin-grams/single-quintic.gram').flatMap(p=>lines(p).map(readLine))],['pair',lines('six-pin-grams/pair-first.jsonl').map(x=>JSON.parse(x))]];const resources=[json('seven-anchor-word-banks.json'),json('six-pin-banks.json'),corpora,sources,[1,2,3,4,5,6].flatMap(i=>lines('six-pin-maps/charts-'+i+'.pack'))];console.log(JSON.stringify(replay(...resources),null,2));
