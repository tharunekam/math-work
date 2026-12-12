function symbolic(){
 const results=[];for(const g of [3,6,9]){const unit=[[1,0],[0,1],[-1,0],[0,-1]], M=new Map(),G=new Set();let maxGramPerSymbol=0,nontrivial=0;
 for(let word=0;word<4**g;word++){const d=Array.from({length:g},(_,i)=>unit[(word>>(2*i))&3]);const dot=(i,j)=>d[i][0]*d[j][0]+d[i][1]*d[j][1];const gram=[],sig=[];
 for(let i=0;i<g;i++)for(let j=i+1;j<g;j++){const a=dot(i,j);gram.push(a);if(Math.floor(i/3)!==Math.floor(j/3))sig.push(a)}
 for(let i=0;i<g;i+=3){const a=dot(i,i+1),b=dot(i,i+2),c=dot(i+1,i+2);sig.push(a+b+c,a-c)}
 const key=sig.join(","),gg=gram.join(",");G.add(gg);const old=M.get(key);if(!old)M.set(key,{first:gg,second:null,count:1});else{old.count++;if(old.first!==gg){if(old.second&&old.second!==gg)throw Error("third Gram class");old.second=gg}}
 }
 for(const v of M.values()){if(v.second)nontrivial++;maxGramPerSymbol=Math.max(maxGramPerSymbol,v.second?2:1)}
 if(g>=6&&M.size!==G.size)throw Error("unexpected symbolic resonance");results.push({g,unitWords:4**g,gramClasses:G.size,symbolicClasses:M.size,nontrivialClasses:nontrivial,maxGramPerSymbol,maxWordFiber:Math.max(...[...M.values()].map(v=>v.count))})}
 return results}
console.log(JSON.stringify(symbolic(),null,2));
