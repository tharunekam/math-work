// Enumerate labelled six-pin targets in the published small positive catalogues. The entries guide the independent exclusion search.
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
const [path,...files]=process.argv.slice(2),bases=JSON.parse(readFileSync(path)).six;
for(const filename of files){const table=JSON.parse(readFileSync(filename));const result=scanReference(bases,table);console.log(JSON.stringify({order:table.n,...result}));}
