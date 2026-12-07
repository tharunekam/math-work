import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const rows=fs.readFileSync(fileURLToPath(new URL('../models.tsv',import.meta.url)),'utf8').trim().split(/\r?\n/).map(s=>s.split(/\s+/));
const rootIDs=[5359,5364,5370,5373,5401,5420,5428,5445,5450,5453,5469,5471,5483];
const models={},residual={};for(const [i,tag,n,word] of rows)if(tag==='K'){(models[n]??=[]).push(word);if(rootIDs.includes(Number(i)))(residual[n]??=[]).push(word);}
function rootedBank(models,residual,options={}) {
  const list=n=>Array.from({length:n},(_,i)=>i);
  const words=w=>{let n=(1+Math.sqrt(1+8*w.length))/2,m=list(n).map(()=>new Int8Array(n)),t=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)m[a][b]=m[b][a]=+w[t++];return m;};
  function perms(a,f,p=0){if(p===a.length){f(a);return;}for(let i=p;i<a.length;i++){[a[i],a[p]]=[a[p],a[i]];perms(a,f,p+1);[a[i],a[p]]=[a[p],a[i]];}}
  const banks=list(9).map(()=>new Set);
  let names=new Int8Array(5);
  function code(M,vs){
    names.fill(-1);let used=0,key=0,hi=0,t=0;
    for(let a=0;a<vs.length;a++)for(let b=a+1;b<vs.length;b++){
      const c=M[vs[a]][vs[b]];
      if(names[c]<0){if(used===4)return -1;names[c]=used++;}
      key=4*key+names[c];if(++t===14){hi=key;key=0;}
    }
    if(t===28)return hi+':'+key;
    return t<14?key:hi*(4**(t-14))+key;
  }
  for(let n=4;n<=8;n++){for(const w of models[n]){let M=words(w);perms(list(n),p=>banks[n].add(code(M,p)));}}
  const residualBank=list(9).map(()=>new Set);
  for(const n of [6,7])for(const w of (residual[n]||[])){
    let M=words(w);perms(list(n),p=>residualBank[n].add(code(M,p)));
  }
  const allCuts=list(12).map(n=>{let v=[];for(let mask=0;mask<(1<<n);mask++){let a=list(n).filter(i=>mask>>i&1);if(a.length>=4&&a.length<=8)v.push(a);}return v.sort((x,y)=>x.length-y.length);});
  return function (w,params={}) {
    const root=words(w),k=root.length,M=list(11).map(()=>new Int8Array(11).fill(-1));
    const chosen=[],stars=[],pairCache=new Map,visits=Array(12).fill(0),counts=Array(5).fill(0),examples=[];
    let survivors=0;
    for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){M[i][j]=M[j][i]=root[i][j];counts[M[i][j]]++;}
    function put(i,j,c){M[i][j]=M[j][i]=c;}
    function cone(v){
      for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){let seen=-1,match=true;for(let l=0;l<5;l++)if(l!==i&&l!==j){let z=5*M[v[i]][v[l]]+M[v[j]][v[l]];if(seen<0)seen=z;else if(z!==seen){match=false;break;}}if(match)return false;}
      return true;
    }
    function valid(cuts){for(const v of cuts){
      let marked=false;for(let a=0;!marked&&a<v.length;a++)for(let b=a+1;b<v.length;b++)if(M[v[a]][v[b]]===4){marked=true;break;}
      let c=code(M,v);
      if(!marked&&v.length>=6){if(v.length>=8||!residualBank[v.length].has(c))return false;}
      if((!marked||v.length<=(options.markedBank??8))&&c!==-1&&!banks[v.length].has(c))return false;
      if(v.length===5&&options.circles!==false&&!cone(v))return false;
    }return true;}
    const singleCuts=list(k).map(i=>allCuts[k+1].filter(v=>v.at(-1)===k&&v.at(-2)===i));
    function star(i,nd){
      if(nd>1)return;
      if(i===k){if(nd===1)stars.push({a:list(k).map(j=>M[j][k]),d:nd});return;}
      for(let c=0;c<5;c++){put(i,k,c);if(valid(singleCuts[i]))star(i+1,nd+(c===4));}
    }
    star(0,0);
    if(params.starsOnly)return {k,stars:stars.length};
    stars.sort((a,b)=>a.d-b.d);
    const pairCuts=allCuts[k+2].filter(v=>v.at(-1)===k+1&&v.at(-2)===k);
    const multiCuts=list(11).map(n=>list(n).map(i=>allCuts[n+1].filter(v=>v.at(-1)===n&&v.at(-2)===i&&v.at(-3)>=k)));
    function writeStar(v,a){for(let x=0;x<k;x++)put(x,v,stars[a].a[x]);}
    function compatibility(a,b){
      const key=stars.length*a+b;if(pairCache.has(key))return pairCache.get(key);
      let sa=list(k).map(x=>M[x][k]),sb=list(k).map(x=>M[x][k+1]),sc=M[k][k+1];
      writeStar(k,a);writeStar(k+1,b);let mask=0;
      for(let c=0;c<5;c++){put(k,k+1,c);if(endpointCap(k+2)&&valid(pairCuts))mask|=1<<c;}
      for(let x=0;x<k;x++){put(x,k,sa[x]);put(x,k+1,sb[x]);}put(k,k+1,sc);
      pairCache.set(key,mask);return mask;
    }
    function endpointCap(){return true;}
    const histogram=stars.map(s=>list(5).map(c=>s.a.filter(x=>x===c).length));
    const roots=list(5).map(c=>counts[c]);
    const pairLinks=[];
    if(k===7)return {size:k,stars:stars.map(s=>s.a.join('')),routed:null};
    let seen=0,tripleFits=0;const accepted=[];
    const why={no_pair:0,five_diameter:0,frequency:0,endpoint:0,subpatterns:0};
    for(let i=0;i<stars.length;i++)for(let j=i+1;j<stars.length;j++){
      const m=compatibility(i,j);pairLinks.push([i,j,m]);}
    const cuts3=allCuts[k+3].filter(v=>v.includes(k)&&v.includes(k+1)&&v.includes(k+2));
    for(let i=0;i<stars.length;i++)for(let j=i+1;j<stars.length;j++)for(let l=j+1;l<stars.length;l++){
      const ij=compatibility(i,j),il=compatibility(i,l),jl=compatibility(j,l);seen++;
      if(!ij||!il||!jl){why.no_pair++;continue;}
      writeStar(k,i);writeStar(k+1,j);writeStar(k+2,l);
      const freq=roots.map((x,c)=>x+histogram[i][c]+histogram[j][c]+histogram[l][c]);
      for(let a=0;a<5;a++)if(ij>>a&1)for(let b=0;b<5;b++)if(il>>b&1)for(let c=0;c<5;c++)if(jl>>c&1){
        let h=freq.slice();h[a]++;h[b]++;h[c]++;tripleFits++;
        if(h[4]+2>7){why.five_diameter++;continue;}
        if(h.slice(0,4).reduce((s,z)=>s+Math.max(0,12-z),0)+2>19){why.frequency++;continue;}
        put(k,k+1,a);put(k,k+2,b);put(k+1,k+2,c);
        if(!endpointCap(k+3)){why.endpoint++;continue;}
        if(!valid(cuts3)){why.subpatterns++;continue;}
        accepted.push({i,j,l,a,b,c,h});}}
    return {size:k,stars:stars.map(s=>s.a.join('')),pairs:pairLinks,triple_signatures:seen,compatible_links:tripleFits,why,accepted};
  };
}
const run=rootedBank(models,residual,{markedBank:5});
console.log(JSON.stringify(rootIDs.map(id=>({id,...run(rows[id][3])})),null,2));
