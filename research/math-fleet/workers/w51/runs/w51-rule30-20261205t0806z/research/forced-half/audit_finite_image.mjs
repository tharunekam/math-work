function auditImage(){
 const states=[0,1,4,5,10,11,14,15],index=new Map(states.map((s,i)=>[s,i])),previous=(mask,y)=>{
  let p=0;for(let left=0;left<2;left++)for(let boundary=0;boundary<2;boundary++){const newBit=y^(left|boundary);if(mask&(1<<((boundary<<1)|newBit)))p|=1<<((left<<1)|boundary);}
  return p;
 };
 const next=states.map(s=>[previous(s,0),previous(s,1)]),weights=[3,12];const pop=x=>x.toString(2).replaceAll("0","").length;
 let profile=states.map(s=>BigInt(s===1)),rows=[],direct=0,codes=[[],[]];for(let width=0;width<=100;width++){
 const summary=weights.map(k=>{const distinct=states.reduce((n,s,i)=>n+((s&k)?profile[i]:0n),0n),single=states.reduce((n,s,i)=>n+(pop(s&k)===1?profile[i]:0n),0n);return{distinct,single};});
 for(let w=0;w<2;w++){codes[w].push(summary[w].single);
 if(width>=3 && codes[w][width]!==codes[w][width-1]+2n*codes[w][width-3])throw Error("singleton recurrence");
 if(width>=1 && 2n*summary[w].distinct!==(1n<<BigInt(width-1))+summary[w].single)throw Error("image multiplicity identity");
 if(width>=1 && width<=20){const hits=new Uint8Array(2**width);for(let x=0;x<2**(width-1);x++){const y=(x>>1)^(x|(2*x+w));if(y>=hits.length)throw Error("support");hits[y]++;direct++;}
 let nn=0,ss=0;for(const c of hits){if(c>2)throw Error("unexpected fiber");if(c>0)nn++;if(c===1)ss++;}
 if(BigInt(nn)!==summary[w].distinct||BigInt(ss)!==summary[w].single)throw Error("scalar exhaustive mismatch");}}
 if([0,1,2,3,4,10,20,30,60,100].includes(width))rows.push({width,white:summary[0].distinct.toString(),black:summary[1].distinct.toString(),white_singletons:summary[0].single.toString(),black_singletons:summary[1].single.toString()});
 const larger=profile.map(()=>0n);for(let i=0;i<states.length;i++)for(const n of next[i])larger[index.get(n)]+=profile[i];profile=larger;}
 return {states,next,exhaustive_direct_steps:direct,largest_direct_output_width:20,exact_recurrence_through:100,counts:rows};
}

console.log(JSON.stringify(auditImage(),null,2));
