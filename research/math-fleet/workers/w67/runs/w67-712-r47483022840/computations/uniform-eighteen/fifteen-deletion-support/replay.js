
function conflictHouse(n){
 const full=(1<<n)-1,size=new Uint8Array(full+1);for(let k=1;k<=full;k++)size[k]=size[k&(k-1)]+1;
 const index=b=>31-Math.clz32(b&-b),choose2=k=>k*(k-1)/2;
 return function solveWord(word,H){
  const G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>full&~(1<<i|1<<j)));let m=0,E=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[m++]==='1'){
   E++;G[i][j]&=~(1<<k);G[i][k]&=~(1<<j);G[j][i]&=~(1<<k);G[j][k]&=~(1<<i);G[k][i]&=~(1<<j);G[k][j]&=~(1<<i);
  }if(word.length!==m)throw Error('invalid word');
  const opts=G.map((graph,i)=>{
   const rows=[];function rec(used,poss,del){
    if(!poss){if(!del)rows.push(used);return;}const root=index(poss|del);
    let br=poss&~graph[root];while(br){const b=br&-br,v=index(b);rec(used|b,poss&graph[v],del&graph[v]);poss^=b;del|=b;br^=b;}
   }rec(0,full^(1<<i),0);return rows;
  });
  const cache=opts.map(()=>new Map),allow=opts.map((_,i)=>full^(1<<i));
  function best(i,a){let v=cache[i].get(a);if(v!==undefined)return v;let b=0;
   for(const m of opts[i]){const p=m&a;if(size[p]>size[b])b=p;}cache[i].set(a,b);return b;}
  const row=opts.map((_,i)=>best(i,allow[i])),target=m-E-H;let nodes=0,witness;
  function visit(){
   nodes++;let f=row.reduce((t,b)=>t+choose2(size[b]),0);if(f<target)return false;
   let pair=null,priority=-1,matched=0,loss=0;
   for(let i=0;i<n;i++)for(let q=row[i]&~((2<<i)-1);q;q&=q-1){
    const j=index(q);if(!(row[j]>>i&1))continue;
    const x=best(i,allow[i]&~(1<<j)),y=best(j,allow[j]&~(1<<i));
    const a=size[row[i]]-size[x],b=size[row[j]]-size[y],both=(1<<i)|(1<<j);
    if(a&&b&&!(matched&both)){matched|=both;loss+=Math.min(size[row[i]]-1,size[row[j]]-1);if(f-loss<target)return false;}
    const score=100*Number(!!(a&&b))+a+b;if(score>priority){pair=[i,j,x,y];priority=score;}
   }
   if(!pair){witness=row.slice();return true;}
   const [i,j,x,y]=pair;for(const [a,b,v] of [[i,j,x],[j,i,y]]){
    const old=row[a];allow[a]^=1<<b;row[a]=v;const ok=visit();row[a]=old;allow[a]^=1<<b;if(ok)return true;
   }return false;
  }
  return {yes:visit(),nodes,witness};
 };
}

const fs=require('node:fs'),{gunzipSync}=require('node:zlib'),assert=require('node:assert/strict');
const receipt=JSON.parse(fs.readFileSync(__dirname+'/receipt.json','utf8'));
const check=conflictHouse(14);
for(const [key,path,h] of [['e219','ordinary219.gz',20],['e220','ordinary220.txt',23]]){
 const file=fs.readFileSync(__dirname+'/'+path),words=(path.endsWith('gz')?gunzipSync(file):file).toString('ascii').trim().split(/\s+/),R=receipt[key].positive.row,pos=receipt[key].positive.word;
 assert.ok(words.includes(pos));let yes=0,nodes=0;for(const w of words){const v=check(w,h);yes+=Number(v.yes);nodes+=v.nodes;}assert.equal(yes,0);assert.equal(nodes,receipt[key].negative.nodes);
 let holes=0,m=0;for(let i=0;i<14;i++)for(let j=i+1;j<14;j++){
 assert.ok(!((R[i]>>j&1)&&(R[j]>>i&1)));
 for(let k=j+1;k<14;k++){const t=(1<<i)|(1<<j)|(1<<k),fork=[i,j,k].some(v=>(R[v]&(t^(1<<v)))===(t^(1<<v)));assert.ok(!fork||pos[m]==='0');holes+=Number(!fork&&pos[m]==='0');m++;}
 }assert.equal(holes,h+1);console.log(JSON.stringify({key,parents:words.length,nodes,negative:yes,positiveH:holes}));
}
