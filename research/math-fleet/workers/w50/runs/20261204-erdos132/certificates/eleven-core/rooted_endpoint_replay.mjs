import fs from 'node:fs';
import { fileURLToPath } from 'node:url';

const rows = fs.readFileSync(fileURLToPath(new URL('../models.tsv',import.meta.url)), 'utf8').trim().split(/\r?\n/).map(line => line.trim().split(/\s+/));
const models = {}, roots = [];
for(const [raw,tag,n,word] of rows) if(tag === 'K') {
  (models[n] ??= []).push(word);
  if(Number(n)>=6) roots.push({id:Number(raw),n:Number(n),word});
}

function rootedBank(models) {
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
    function valid(cuts){for(const v of cuts){let c=code(M,v);if(c!==-1&&!banks[v.length].has(c))return false;if(v.length===5&&!cone(v))return false;}return true;}
    const singleCuts=list(k).map(i=>allCuts[k+1].filter(v=>v.at(-1)===k&&v.at(-2)===i));
    function star(i,nd){
      if(nd+10-k>7)return;
      if(i===k){if(nd)stars.push({a:list(k).map(j=>M[j][k]),d:nd});return;}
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
    function endpointCap(n) {
      const ends=[];
      for(let a=0;a<n;a++){for(let b=0;b<n;b++)if(b!==a&&M[a][b]===4){ends.push(a);break;}}
      if(ends.length<4)return true;
      for(const a of ends){let z=[0,0,0,0];for(const b of ends)if(a!==b&&M[a][b]<4&&++z[M[a][b]]>2)return false;}
      for(const a of ends)for(const b of ends)if(a<b&&M[a][b]===4){
        const signs=new Int8Array(n);for(const v of ends)if(v!==a&&v!==b&&!signs[v]){
          signs[v]=1;let q=[v];for(let it=0;it<q.length;it++){let x=q[it];for(const y of ends)if(y!==x&&y!==a&&y!==b&&M[x][y]===4){
            if(signs[x]===signs[y])return false;if(!signs[y]){signs[y]=-signs[x];q.push(y);}
          }}
        }
      }
      return true;
    }
    function extend(start){
      const n=k+chosen.length;
      if(++visits[n]>(params.limit??1e8))throw Error('Node limit at '+n);
      if(n===11){survivors++;if(examples.length<3)examples.push(list(11).flatMap(i=>list(11).slice(i+1).map(j=>M[i][j])).join(''));return;}
      for(let s=start;s<stars.length;s++){
        if(counts[4]+(11-n)*stars[s].d>7)break;
        let masks=chosen.map(t=>compatibility(t,s));if(masks.includes(0))continue;
        writeStar(n,s);for(const c of stars[s].a)counts[c]++;chosen.push(s);
        function links(i){
          if(i===n){
            let deficit=0;for(let c=0;c<4;c++)deficit+=Math.max(0,12-counts[c]);
            if(deficit+10-n<=55-(n+1)*n/2&&(n<10||counts[4]>=2)&&endpointCap(n+1))extend(s+1);
            return;
          }
          for(let c=0;c<5;c++)if(masks[i-k]>>c&1){put(i,n,c);counts[c]++;if(counts[4]+10-n<=7&&valid(multiCuts[n][i]))links(i+1);counts[c]--;}
        }
        links(k);chosen.pop();for(const c of stars[s].a)counts[c]--;
      }
    }
    extend(0);
    return {k,stars:stars.length,pairs:pairCache.size,visits:visits.slice(k),survivors,examples};
  };
}
const first=Number(process.argv[2]),last=Number(process.argv[3]);
if(!Number.isInteger(first)||!Number.isInteger(last)||first>last)throw Error('Expected inclusive first and last root ID');
if(process.argv[4]==='--allow-seven-residual') {
  const extra='001122030112332132301';
  models[7].push(extra);
  roots.push({id:5470,n:7,word:extra});
}
const check=rootedBank(models);
let count=0, survivors=0;
for(const root of roots) if(first<=root.id&&root.id<=last) {
  const result=check(root.word);
  console.log(JSON.stringify({id:root.id,word:root.word,...result}));
  count++;survivors+=result.survivors;
}
console.log(JSON.stringify({first,last,count,survivors}));
if(!count) process.exitCode=1;
