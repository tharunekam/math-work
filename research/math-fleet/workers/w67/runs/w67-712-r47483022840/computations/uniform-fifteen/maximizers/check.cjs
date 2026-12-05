function rowMaxSets(word,n){
 const lim=1<<n,full=lim-1,pc=new Uint8Array(lim);for(let i=1;i<lim;i++)pc[i]=pc[i>>1]+(i&1);
 const link=Array.from({length:n},()=>Array(n).fill(0));let bit=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[bit++]==='1')for(const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]]){link[a][b]|=1<<c;link[a][c]|=1<<b;}
 return link.map((row,i)=>{const ind=new Uint8Array(lim);ind[0]=1;let max=0,sub=[];
 for(let s=1;s<lim;s++){if(s>>i&1)continue;const m=s&(s-1);if(!ind[m]||(row[31-Math.clz32(s^m)]&m))continue;ind[s]=1;if(pc[s]<max)continue;if(pc[s]>max){max=pc[s];sub=[];}sub.push(s);}
 return {max,sets:sub};});
}
function maxima(row,callback){
 const n=row.length,owners=Array(n).fill(-1);let nodes=0,sol=0;
 function go(k){nodes++;if(k===n){sol++;callback?.(owners.slice());return;}
 let current=-1,opts=null;for(let i=0;i<n;i++)if(owners[i]===-1){const choices=row[i].sets.filter(s=>owners.every((t,j)=>t<0||!(s>>j&1)||!(t>>i&1)));
 if(!choices.length)return;if(!opts||choices.length<opts.length){current=i;opts=choices;}}
 for(const s of opts){owners[current]=s;go(k+1);owners[current]=-1;}
 }go(0);return {nodes,sol};}
function classify(word,rows){
 const n=rows.length,arc=(i,j)=>!!(rows[i]>>j&1),blank=(i,j)=>i===j||(!arc(i,j)&&!arc(j,i));
 let trans=true;for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++)if(blank(i,j)&&blank(j,k)&&!blank(i,k))trans=false;
 let pos=0,match=true;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
  const fdf=[[i,j,k],[j,k,i],[k,i,j]].every(([a,b,c])=>!(arc(a,b)&&arc(a,c))&&(!blank(a,b)||!blank(a,c)));
  if(fdf!==(word[pos++]==='1'))match=false;}
 let c4=false;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(arc(i,j))for(let k=0;k<n;k++)if(arc(j,k)&&blank(i,k))for(let l=0;l<n;l++)if(arc(k,l)&&arc(l,i)&&blank(j,l))c4=true;
 const d=rows.map((_,i)=>rows.filter(v=>v>>i&1).length);
 return {trans,match,c4,indegree:d};
}
function quotient(a){
 const n=a.length,m=new Map();for(let i=0;i<n;i++){const inc=a.reduce((s,row,j)=>s+((row>>i&1)<<j),0),key=a[i]+','+inc;
   if(!m.has(key))m.set(key,[]);m.get(key).push(i);}
 const cells=[...m.values()];return {weight:cells.map(s=>s.length),out:cells.map(g=>cells.reduce((s,h,j)=>s+((a[g[0]]>>h[0]&1)<<j),0))};
}
function iso(a,b,count){
 if(a.weight.length!==b.weight.length)return 0;const n=a.weight.length,mask=(1<<n)-1,A=a.out,B=b.out,map=Array(n).fill(-1);
 function signatures(x){return x.weight.map((w,i)=>{const to=[],from=[],blank=[];
   for(let j=0;j<n;j++){if(x.out[i]>>j&1)to.push(x.weight[j]);else if(x.out[j]>>i&1)from.push(x.weight[j]);else blank.push(x.weight[j]);}
   return [w,to.sort(),from.sort(),blank.sort()].join('|');});}
 const p=signatures(a),q=signatures(b),opts=p.map(k=>q.reduce((s,v,i)=>s+((k===v)<<i),0)),pc=new Uint8Array(1<<n);
 for(let i=1;i<pc.length;i++)pc[i]=pc[i>>1]+(i&1);
 function search(used,left){if(!left)return 1;let min=n+1,chosen=-1,candidates=0;
   for(let i=0;i<n;i++)if(map[i]===-1){let x=opts[i]&~used;
     for(let j=0;j<n&&x;j++)if(map[j]>=0){let m=0;for(let t=x;t;t&=t-1){const v=31-Math.clz32(t&-t);
       if((A[i]>>j&1)===(B[v]>>map[j]&1)&&(A[j]>>i&1)===(B[map[j]]>>v&1))m|=1<<v;}x=m;}
     if(!x)return 0;if(pc[x]<min){min=pc[x];chosen=i;candidates=x;}}
   let ways=0;for(let s=candidates;s;s&=s-1){map[chosen]=31-Math.clz32(s&-s);ways+=search(used|(s&-s),left-1);map[chosen]=-1;if(ways&&!count)return ways;}return ways;
 }return search(0,n);
}
function classifyFixed(items){
 const fact=n=>{let x=1n;for(let i=2;i<=n;i++)x*=BigInt(i);return x;};const classes=[];
 items.forEach((r,index)=>{r.sol.forEach(row=>{const q=quotient(row);let c=classes.find(x=>iso(q,x.q,false));
   if(c){if(c.ordinary!==index)throw Error('ordinary roster overlap');c.fixed++;return;}
   const auto=BigInt(iso(q,q,true))*q.weight.reduce((n,x)=>n*fact(x),1n);if(fact(15)%auto)throw Error('orbit size');
   classes.push({ordinary:index,fixed:1,auto:auto.toString(),labelled:(fact(15)/auto).toString(),q,representative:row});
 });});return classes;
}
function directAudit(word,rows){
 const n=rows.length,table=new Uint8Array(n*n*n);let pos=0;
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
  const accept=i===j&&j===k?false:i===j?!!(rows[i]>>k&1):j===k?!!(rows[j]>>i&1):word[pos++]==='1';
  for(const [a,b,c] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])table[a*n*n+b*n+c]=+accept;
 }
 let accepted=table.reduce((s,v)=>s+v,0),quads=0;const f=(a,b,c)=>table[a*n*n+b*n+c];
 for(let a=0;a<n;a++)for(let b=a;b<n;b++)for(let c=b;c<n;c++)for(let d=c;d<n;d++){
   if(f(a,b,c)&&f(a,b,d)&&f(a,c,d)&&f(b,c,d))throw Error('four-position tetrahedron');quads++;}
 if(accepted!==1875)throw Error('numerator');return quads;
}
const {readFileSync}=require('node:fs'),{join}=require('node:path');const words=readFileSync(join(__dirname,'../ordinary275.txt'),'utf8').trim().split(/\s+/);
const fixed=words.map(word=>{const d=rowMaxSets(word,15);if(d.some(x=>x.max!==5))throw Error('row maximum');
 const sol=[];let quads=0;const r=maxima(d,row=>{const v=classify(word,row);if(!v.trans||!v.match||v.c4||v.indegree.some(x=>x!==5))throw Error('multipartite condition');
 quads+=directAudit(word,row);sol.push(row);});return {r,quads,sol};});
const orbits=classifyFixed(fixed);const labelled=orbits.reduce((s,c)=>s+BigInt(c.labelled),0n);
if(orbits.length!==16||labelled!==680891463252n||fixed.reduce((s,r)=>s+r.quads,0)!==865980)throw Error('census');
console.log(JSON.stringify({fixed,orbits}));
