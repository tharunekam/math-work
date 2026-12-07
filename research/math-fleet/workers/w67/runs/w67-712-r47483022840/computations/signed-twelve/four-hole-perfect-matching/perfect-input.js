function parseE72Orientations(parentText,rowText){
 const triples=[];for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)for(let c=b+1;c<10;c++)triples.push((1<<a)|(1<<b)|(1<<c));
 const parents=parentText.trim().split("\n").map(line=>triples.filter((_,i)=>line[i]==="1"));
 const records=[];
 for(const line of rowText.trim().split("\n")){
   const words=line.split(/\s+/).map(Number),index=words.shift(),rows=words,ordinary=new Set(parents[index]);
   const holes=triples.filter(t=>!ordinary.has(t)&&!rows.some((mask,v)=>(t>>v&1)&&(mask&(t^(1<<v)))===(t^(1<<v))));
   if(holes.length!==3)throw Error("bad hole census");
   if((holes[0]&holes[1])||(holes[0]&holes[2])||(holes[1]&holes[2]))continue;
   const isolated=1023^(holes[0]|holes[1]|holes[2]),iso=31-Math.clz32(isolated);
   if(isolated!==(1<<iso))throw Error("bad isolated mark");
   records.push({index,rows,holes,iso});
 }
 if(parents.length!==1454||records.length!==2299)throw Error("ordinary/direction count mismatch");
 return {parents,records};
}
module.exports=parseE72Orientations;
