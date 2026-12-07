function directDomains(word,B){
 const n=15,V=Array.from({length:n},(_,i)=>i),domain=V.map(()=>Array.from({length:3},()=>Array.from({length:B+1},()=>[]))),triples=[];
 let p=0;for(let a of V)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(word[p++]==='1')triples.push([a,b,c]);
 for(let i of V){const pairs=triples.filter(t=>t.includes(i)).map(t=>t.filter(z=>z!==i));
   function rec(at,mask,size,cost){
     if(size>=4)domain[i][size-4][cost].push(mask);if(size===6)return;
     for(let v=at;v<n;v++)if(v!==i){
       let k=cost;for(const [a,b] of pairs)if((v===a&&(mask>>b&1))||(v===b&&(mask>>a&1)))k++;
       if(k<=B)rec(v+1,mask|1<<v,size+1,k);
     }
   }rec(0,0,0,0);
 }return domain;
}
module.exports=directDomains;
