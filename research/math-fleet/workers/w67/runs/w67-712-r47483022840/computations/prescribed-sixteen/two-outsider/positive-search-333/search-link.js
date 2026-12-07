function searchOldLink(n,edges,pair,include,target,seed,steps) {
 const pairs=[],id=Array.from({length:n},()=>Array(n).fill(-1)),clauses=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
 const old=new Set(edges);
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let z=y+1;z<n;z++)
  if(old.has(1<<x|1<<y|1<<z))clauses.push([id[x][y],id[x][z],id[y][z]]);
 const N=pairs.length,by=Array.from({length:N},()=>[]);
 for(const[a,b,c]of clauses){by[a].push([b,c]);by[b].push([a,c]);by[c].push([a,b]);}
 const anchor=id[pair[0]][pair[1]],rnd=()=>{seed=Math.imul(seed,1664525)+1013904223|0;return seed>>>0;};
 let f=new Uint8Array(N),ban=new Int16Array(N),best=0,record=null,size=0;
 function put(v,on){for(const[a,b]of by[v]){if(f[b])ban[a]+=on;if(f[a])ban[b]+=on;}f[v]=on===1?1:0;size+=on;}
 function valid(t){return t!==anchor&&!f[t]&&!ban[t];}
 function shuffle(ls){for(let i=ls.length-1;i>0;i--){let j=rnd()%(i+1);const x=ls[i];ls[i]=ls[j];ls[j]=x;}}
 const ids=Array.from({length:N},(_,i)=>i);
 function saturate(tried){shuffle(ids);for(const i of ids)if(valid(i)){put(i,1);if(tried)tried.push([i,1]);}}
 function seedState(){
   f.fill(0);ban.fill(0);size=0;
   if(include)put(anchor,1);
   if(rnd()%3===0){
     const z=rnd()%n,links=ids.filter(i=>{const[a,b]=pairs[i];return a!==z&&b!==z&&old.has(1<<a|1<<b|1<<z);});
     shuffle(links);
     for(const k of links)if(valid(k))put(k,1);
   }else{
     const mask=rnd()%(1<<n);
     for(let i=0;i<N;i++){const[a,b]=pairs[i];if(((mask>>a^mask>>b)&1)&&valid(i))put(i,1);}
   }
   saturate(null);
 }
 seedState();let atBest=0;for(let i=0;i<steps;i++){
   if(size>best){best=size;record=f.slice();atBest=0;}if(size===best)atBest++;if(size>=target)break;
   if(i%500===499){if(rnd()%3)seedState();else {f.fill(0);ban.fill(0);size=0;for(let j=0;j<N;j++)if(record[j])put(j,1);}continue;}
   let t=-1,targetBan=1+(rnd()%100<60?0:rnd()%100<65?1:2);for(let j=0;j<35;j++){const k=rnd()%N;if(k!==anchor&&!f[k]&&ban[k]&&ban[k]<=targetBan){t=k;break;}}
   if(t<0)continue;
   const oldSize=size,history=[];
   for(const[a,b]of by[t])if(f[a]&&f[b]){const r=a===anchor?b:b===anchor?a:rnd()%2?a:b;put(r,-1);history.push([r,-1]);}
   put(t,1);history.push([t,1]);saturate(history);
   if(size<oldSize&&(size<best-4||rnd()%100>((oldSize-size)===1?35:10)))
     for(let j=history.length-1;j>=0;j--)put(history[j][0],-history[j][1]);
 }
 if(size>best){best=size;record=f.slice();}
 return {best,link:record?pairs.filter((_,i)=>record[i]).map(([a,b])=>1<<a|1<<b):null,atBest};
}
if(typeof module!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 for(const old of [272,269]){
  const words=fs.readFileSync(path.join(__dirname,"precursors-"+old+".txt"),"utf8").trim().split(/\s+/);
  const hist={};
  for(const[i,word]of words.entries()){
   const edges=[];let j=0;for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++,j++)
    if(word[j]==="1")edges.push(1<<a|1<<b|1<<c);
   const include=old===272,seed=include?89391341+i*11321:(398919+(i+1)*15581)>>>0;
   const r=searchOldLink(15,edges,[0,1],include,333-old,seed,include?4000:8000);
   hist[r.best]=(hist[r.best]||0)+1;
  }
  console.log(old,JSON.stringify(hist));
 }
}
