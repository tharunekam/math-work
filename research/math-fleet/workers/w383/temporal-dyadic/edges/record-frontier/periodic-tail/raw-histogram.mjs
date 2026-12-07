function verify(p){
 if(![2,4,8,16,32,64].includes(p))throw Error('p must divide 64');
 let mask=(1n<<BigInt(p))-1n,alt=0n;for(let t=1;t<p;t+=2)alt|=1n<<BigInt(t);
 const ids=new Map(),vertices=[],out=[],back=[];
 const id=(a,b)=>{const key=a.toString(16)+','+b.toString(16);let i=ids.get(key);if(i!==undefined)return i;
  i=vertices.length;ids.set(key,i);vertices.push([a,b]);back.push([]);return i;};
 const roots=[id(mask,alt),id(mask,alt^mask)];
 for(let i=0;i<vertices.length;i++){
  const [a,b]=vertices[i];let bits=a|b,c=0n,bit=0,place=1n;
  for(let t=0;t<p;t++){if(bit)c|=place;bit^=Number(bits&1n);place<<=1n;bits>>=1n;}
  out[i]=bit?[]:[id(b,c),id(b,c^mask)];
  for(const dest of out[i])back[dest].push(i);
 }
 const n=out.length,rem=Int32Array.from(out.map(z=>z.length));
 const longest=new Int32Array(n),shortest=new Int32Array(n).fill(0x3fffffff),todo=[];
 for(let i=0;i<n;i++)if(!rem[i]){todo.push(i);shortest[i]=0;}
 for(let q=0;q<todo.length;q++){let w=todo[q];for(const v of back[w]){
  longest[v]=Math.max(longest[v],longest[w]+1);shortest[v]=Math.min(shortest[v],shortest[w]+1);
  if(--rem[v]===0)todo.push(v);
 }}
 const live=vertices.map((x,i)=>rem[i]?i:-1).filter(i=>i>=0),held=live.map(i=>({
 pair:vertices[i].map(z=>'0x'+z.toString(16)),next:out[i].filter(k=>rem[k]).map(k=>vertices[k].map(z=>'0x'+z.toString(16)))
 }));
 const starts=[alt,alt^mask].map(a=>ids.get(a.toString(16)+','+a.toString(16)));
 if(starts.some(i=>i===undefined||rem[i]!==0))throw Error('first defect infinite');
 const rmin=starts.map(i=>shortest[i]+1),rmax=starts.map(i=>longest[i]+1);
 if(rmin[0]!==rmin[1]||rmax[0]!==rmax[1])throw Error('phase disagreement');
 let witnesses={};for(const [how,rank] of [['shortest',shortest],['longest',longest]]){
 let state=starts[0],bitpos=3,word=1n;
 while(out[state].length){const k=out[state].findIndex(w=>rank[w]+1===rank[state]);if(k===-1)throw Error('missing ranking');
 if(k)word|=1n<<BigInt(bitpos);bitpos++;state=out[state][k];}
 const wanted=2+rank[starts[0]]+1,mask=(1n<<BigInt(wanted+1))-1n;let v=word;
 for(let i=0;i<p;i++)v=(v^((v<<1n)|(v<<2n)))&mask;
 if((v^word)!==(1n<<BigInt(wanted)))throw Error('witness mismatch');
 witnesses[how]={physical_seed:'0x'+word.toString(16),first_defect:2,first_difference:wanted};}
 let layer=new Map([[starts[0],1n]]),hist=[];
 for(let d=1;layer.size;d++){
 if(d>rmax[0])throw Error('rank exceeded in path histogram');
 let next=new Map(),dead=0n;for(const [v,count] of layer){if(!out[v].length){dead+=count;continue;}for(const w of out[v])next.set(w,(next.get(w)||0n)+count);}
 hist.push(String(dead));layer=next;
 }
 return {p,states:n,live:held,witnesses,offset_histogram:hist,minimum_difference_after_first_checker_defect:rmin[0],
 maximum_difference_after_first_checker_defect:rmax[0],first_difference_offset_convention:'a defect already at coordinate k gives first lag-p discrepancy at k+offset'};
}
console.log(JSON.stringify(verify(64),null,2));
