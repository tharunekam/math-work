import{readFileSync}from"node:fs";

function verifySixActiveCatalogue(expected) {
 const subsets=(k)=>Array.from({length:1<<k},(_,v)=>v),bit=(v,k)=>(v>>k)&1;
 const stats=[];
 for(const [m,n]of [[2,4],[3,3]]){
  const good=new Set();
  for(const w of subsets(m*n)){
   const inStart=Array(m+n).fill(0);
   for(let i=0;i<m;i++)for(let j=0;j<n;j++)inStart[bit(w,i*n+j)?m+j:i]++;
   if(inStart.every(t=>t>0))good.add(w);
  }
  const transform=(word,l,r,flip)=>{
   let result=0;for(let i=0;i<m;i++)for(let j=0;j<n;j++){
    const v=bit(word,i*n+j);
    if(flip){if(!v)result+=1<<(r[j]*m+l[i]);}else if(v)result+=1<<(l[i]*n+r[j]);
   }return result;
  };
  const perms=k=>{let s=[[]];for(let i=0;i<k;i++)s=s.flatMap(p=>Array.from({length:i+1},(_,u)=>[...p.slice(0,u),i,...p.slice(u)]));return s;};
  const left=perms(m),right=perms(n),orbits=[];
  while(good.size){
   const representative=Math.min(...good),orbit=new Set();
   for(const l of left)for(const r of right){orbit.add(transform(representative,l,r,false));if(m===n)orbit.add(transform(representative,l,r,true));}
   if(![...orbit].every(w=>good.delete(w)))throw new Error("Invalid orbit");
   const K=m+n,arr=Array.from({length:K},()=>Array(K).fill(false));
   for(let i=0;i<m;i++)for(let j=0;j<n;j++){if(bit(representative,i*n+j))arr[i][m+j]=true;else arr[m+j][i]=true;}
   const paths=new Set(),cycles=new Set();
   for(let a=0;a<K;a++)for(let b=0;b<K;b++)if(arr[a][b])for(let c=0;c<K;c++)if(arr[b][c]&&a!==c){
    paths.add([a,b,c].sort((x,y)=>x-y).join(""));
    for(let d=0;d<K;d++)if(arr[c][d]&&arr[d][a])cycles.add([a,b,c,d].sort((x,y)=>x-y).join(""));
   }
   const faces=[...paths].sort().map(s=>[...s].map(Number));
   const squareMasks=[...cycles].sort().map(s=>faces.reduce((mask,face,i)=>face.every(u=>s.includes(String(u)))?mask|(1<<i):mask,0)).sort((a,b)=>a-b);
   let families=0,least=K*K,numLeast=0;
   for(const mask of subsets(faces.length))if(squareMasks.every(q=>(q&mask)!==0)){
    const entries=mask.toString(2).replace(/0/g,"").length;families++;if(entries<least){least=entries;numLeast=1;}else if(entries===least)numLeast++;
   }
   orbits.push({m,n,word:representative,labels:orbit.size,faces,squares:squareMasks,families,minFaces:least,minCount:numLeast});
  }
  stats.push(...orbits);
 }
 const normal=x=>({...x,squares:x.squares.slice().sort((a,b)=>a-b)});
 if(JSON.stringify(stats)!==JSON.stringify(expected.map(normal)))throw new Error("Independent active-orientation census mismatch");
 return {orientations:stats.length,labeled_two_by_four:stats.filter(x=>x.m===2).reduce((a,x)=>a+x.labels,0),
  labeled_three_by_three:stats.filter(x=>x.m===3).reduce((a,x)=>a+x.labels,0),
  complete_active_face_families:stats.reduce((a,x)=>a+x.families,0),representatives:stats.map(x=>({sides:[x.m,x.n],word:x.word,labels:x.labels,path_faces:x.faces.length,squares:x.squares.length,complete_masks:x.families,minimum_missing_active_faces:x.minFaces,minimum_size_masks:x.minCount}))};
}

const catalogue=JSON.parse(readFileSync(new URL("./six-active-catalogue.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifySixActiveCatalogue(catalogue),null,2));
