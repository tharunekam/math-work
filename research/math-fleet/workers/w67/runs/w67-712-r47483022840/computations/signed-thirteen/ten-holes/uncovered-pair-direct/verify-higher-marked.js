function markedHigher(words13,words15) {
  function triples(n) {
    const list=[];
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)list.push((1<<a)|(1<<b)|(1<<c));
    return list;
  }
  function check(n,family) {
    const set=new Set(family);
    if(set.size!==family.length)throw Error("duplicate edge");
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
      const q=(1<<a)|(1<<b)|(1<<c)|(1<<d);
      if([a,b,c,d].every(i=>set.has(q^(1<<i))))throw Error("tetrahedron");
    }
  }
  function profile(words,n,expected) {
    const masks=triples(n);
    return words.map((word,i)=>{
      if(word.length!==masks.length||!/^[01]+$/.test(word))throw Error("invalid word "+i);
      const family=masks.filter((_,j)=>word[j]==="1");
      check(n,family);
      if(family.length!==expected)throw Error("wrong parent size "+i);
      const degrees=Array.from({length:n},(_,v)=>family.filter(t=>(t>>>v)&1).length);
      return {index:i,family,degrees,max:Math.max(...degrees)};
    });
  }
  function clone(n,family,v) {
    const child=family.concat(family.filter(t=>(t>>>v)&1).map(t=>(t^(1<<v))|(1<<n)));
    check(n+1,child);
    if(child.some(t=>((t>>>v)&1)&&((t>>>n)&1)))throw Error("marked pair covered");
    return {vertices:n+1,edges:child.length,pair:[v,n],family:child.sort((a,b)=>a-b)};
  }
  const thirteen=profile(words13,13,174), fifteen=profile(words15,15,275);
  const pick=thirteen.find(p=>p.max===42);
  const c14=clone(13,pick.family,pick.degrees.indexOf(42));
  const classOf=v=>v<5?0:v<10?1:2;
  const base14=triples(14).filter(t=>{
    const counts=[0,0,0];
    for(let v=0;v<14;v++)if(t>>v&1)counts[classOf(v)]++;
    if(counts.every(k=>k===1))return true;
    return [0,1,2].some(i=>counts[i]===2&&counts[(i+1)%3]===1);
  });
  check(14,base14);
  if(base14.length!==220)throw Error("incorrect cyclic construction");
  const c15=clone(14,base14,10), c16=clone(15,fifteen[0].family,0);
  if(c14.edges!==216||c15.edges!==270||c16.edges!==330)throw Error("wrong lower witness");
  if(thirteen.length!==138||thirteen.some(x=>x.max>42))throw Error("order 13 cap");
  if(fifteen.length!==8||fifteen.some(x=>x.max!==55))throw Error("order 15 cap");
  return {thirteen_degrees:thirteen.map(x=>x.degrees),fifteen_degrees:fifteen.map(x=>x.degrees),
    exact_uncovered_pair:{14:216,15:270},interval_16:[330,332],witnesses:[c14,c15,c16]};
}
const fs=require("node:fs"),assert=require("node:assert/strict"),path=require("node:path");
const read=file=>fs.readFileSync(path.join(__dirname,file),"utf8").trim().split(/\s+/);
const result=markedHigher(read("ordinary174.txt"),read("ordinary275.txt"));
assert.deepEqual(result,JSON.parse(fs.readFileSync(path.join(__dirname,"higher-marked.json"),"utf8")));
console.log(JSON.stringify({rank13:result.thirteen_degrees.length,rank15:result.fifteen_degrees.length,exact:result.exact_uncovered_pair,interval16:result.interval_16}));
