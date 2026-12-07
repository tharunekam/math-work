function highParentScan(words,d,start=0,end=words.length,stage=0) {
 const f=d-126,n=13,P=1<<n,pc=new Uint8Array(P);for(let i=1;i<P;i++)pc[i]=pc[i>>1]+(i&1);
 const triples=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)triples.push([i,j,k]);
 const counts={words:0,oldPairs:0,pairsWithMarks:0,bothMarks:0,xCompatible:0,newLinkBudget:0,records:[]};
 const ind5=(rem,link)=>{let out=[];function rec(rest,take,chosen){if(!take){out.push(chosen);return;}while(pc[rest]>=take){let a=rest&-rest;rest^=a;let i=31-Math.clz32(a);rec(rest&~link[i],take-1,chosen|a);}}rec(rem,5,0);return out;};
 for(let h=start;h<end;h++){const w=words[h];counts.words++;const deg=Array(n).fill(0),nb=Array.from({length:n},()=>new Uint16Array(n));for(let t=0;t<triples.length;t++)if(w[t]==='1'){
  let [a,b,c]=triples[t];deg[a]++;deg[b]++;deg[c]++;nb[a][b]|=1<<c;nb[b][a]|=1<<c;nb[a][c]|=1<<b;nb[c][a]|=1<<b;nb[b][c]|=1<<a;nb[c][b]|=1<<a;
 }
 for(let u=0;u<n;u++)if(deg[u]>=40&&deg[u]<=46)for(let v=u+1;v<n;v++)if(deg[v]>=40&&deg[v]<=46&&pc[nb[u][v]]===f){counts.oldPairs++;
  const rem=P-1^(1<<u)^(1<<v),X=nb[u][v],U=ind5(rem,nb[u]),V=ind5(rem,nb[v]);if(!U.length||!V.length)continue;counts.pairsWithMarks++;
  const pp=46-deg[u],qq=46-deg[v],target=45-pp-qq;
  for(const a of U)for(const b of V){counts.bothMarks++;if(a&b&X)continue;counts.xCompatible++;

  }
 }
 }
 return counts;
}
function checkFiveSets(words){
 const ps=Array.from({length:13},(_,i)=>1<<i),pop=x=>{let a=0;for(;x;x&=x-1)a++;return a;};
 const triples=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++)triples.push(ps[i]|ps[j]|ps[k]);
 const sets=[];for(let i=1;i<8192;i++)if(pop(i)===5)sets.push(i);const tables={7:[0,0,0,0],8:[0,0,0,0]};
 for(const s of words){const F=new Set(triples.filter((t,i)=>s[i]==='1'));if(F.size!==173)throw Error('E173');
  const row=ps.map(p=>[...F].filter(t=>t&p).map(t=>t^p));const independent=row.map((r,i)=>{if(r.length<40||r.length>46)return [];const partial=[];for(const t of sets)if(!(t&ps[i])&&r.every(e=>(t&e)!==e))partial.push(t);return partial;});
  for(let i=0;i<13;i++)if(row[i].length>=40&&row[i].length<=46)for(let j=i+1;j<13;j++)if(row[j].length>=40&&row[j].length<=46){
   const x= row[i].filter(t=>t&ps[j]).reduce((s,t)=>s|(t^ps[j]),0),h=tables[pop(x)];
   if(!h)continue;h[0]++;const u=independent[i].filter(s=>!(s&ps[j])),v=independent[j].filter(s=>!(s&ps[i]));
   if(u.length&&v.length)h[1]++;for(const l of u)for(const r of v){h[2]++;if(!(l&r&x))h[3]++;}
  }
 }
 return tables;
}
const fs=require('node:fs'),zlib=require('node:zlib');const words=zlib.gunzipSync(fs.readFileSync(process.argv[2])).toString('ascii').trim().split(/\s+/).filter(w=>w.length===286&&w.split('1').length===174);if(words.length!==13577)throw Error('input count');const first=[133,134].map(d=>highParentScan(words,d));const second=checkFiveSets(words);for(const [i,d] of [133,134].entries()){const x=first[i],v=[x.oldPairs,x.pairsWithMarks,x.bothMarks,x.xCompatible];if(v.join()!==second[d-126].join()||x.xCompatible)throw Error('13-parent discrepancy');}console.log(JSON.stringify(second));
