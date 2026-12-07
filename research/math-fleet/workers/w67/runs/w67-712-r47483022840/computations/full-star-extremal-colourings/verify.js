"use strict";
function colourCore(n,w,limit=500000){
 const pairs=[],clauses=[],ids=Array.from({length:n},()=>Array(n).fill(-1));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){ids[a][b]=pairs.length;pairs.push([a,b]);}
 let k=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,k++)
   if(w[k]==="1")clauses.push([ids[a][b],ids[a][c],ids[b][c]]);
 const signs=new Int8Array(pairs.length);signs[0]=1;
 let nodes=0,forced=0;
 function solve(val){
   nodes++;if(nodes>limit)throw Error("search budget");
   for(;;){
     let changed=false,unsolved=0;
     const weights=new Int16Array(pairs.length);
     for(const ci of clauses)for(const sign of [1,-1]){
       let satisfied=false,last=0,count=0;
       for(const j of ci){if(val[j]===sign){satisfied=true;break;}
         if(val[j]===0){last=j;count++;}}
       if(satisfied) continue;
       unsolved++;
       if(count===0)return null;
       if(count===1){val[last]=sign;forced++;changed=true;}
       else for(const j of ci)if(!val[j])weights[j]+=count===2?16:1;
     }
     if(unsolved===0)return val;
     if(changed)continue;
     let pivot=-1;
     for(let j=0;j<val.length;j++)if(!val[j] && (pivot<0||weights[j]>weights[pivot]))pivot=j;
     for(const sign of [1,-1]){
       const child=val.slice();child[pivot]=sign;
       const witness=solve(child);if(witness)return witness;
     }
     return null;
   }
 }
 try{
   const out=solve(signs);
   if(!out)return {status:"uncolourable",nodes,forced};
   const colors=Array.from(out,v=>v<0?0:1);
   if(clauses.some(([i,j,k])=>colors[i]===colors[j]&&colors[i]===colors[k]))
     throw Error("invalid witness");
   return {status:"colourable",nodes,forced,colors:colors.join("")};
 }catch(e){if(e.message!=="search budget")throw e;return {status:"search budget",nodes,forced};}
}

"use strict";
function verifyLift(n,ordinary,word,colors){
  if(word.length!==n*(n-1)*(n-2)/6||colors.length!==n*(n-1)/2)throw Error("bit lengths");
  if(/[^01]/.test(word)||/[^01]/.test(colors))throw Error("binary encoding");
  const N=n+2;
  const a=new Uint8Array(1<<N);
  let old=0,marked=0,size=0,p=0,t=0;
  function put(x){if(a[x])throw Error("duplicate edge");a[x]=1;size++;if((x&3)===3)marked++;}
  for(let x=0;x<n;x++){
    put(3|1<<(x+2));
    for(let y=x+1;y<n;y++){
      put((colors[p++]==="1"?1:2)|1<<(x+2)|1<<(y+2));
      for(let z=y+1;z<n;z++)if(word[t++]==="1"){put(1<<(x+2)|1<<(y+2)|1<<(z+2));old++;}
    }
  }
  if(marked!==n||old!==ordinary||size!==ordinary+n*(n-1)/2+n)throw Error("counts");
  let checks=0;
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++)for(let l=k+1;l<N;l++){
    checks++;const x=1<<i,y=1<<j,z=1<<k,w=1<<l;
    if(a[x|y|z]&&a[x|y|w]&&a[x|z|w]&&a[y|z|w])throw Error("tetrahedron");
  }
  return {order:N,marked,edges:size,quadruples:checks};
}

if(typeof module!=="undefined"&&require.main===module){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),zlib=require("node:zlib");
  const repo=process.argv[2],regenerate=process.argv.includes("--regenerate");
  if(!repo)throw Error("Usage: node verify.js /path/to/math-work [--regenerate]");
  const input=JSON.parse(fs.readFileSync(path.join(__dirname,"inputs.json"),"utf8"));
  const receipts={};
  for(const [tag,data] of Object.entries(input)){
    const {n,oid,bytesPerRow}=data,e=Number(tag);
    const raw=cp.execFileSync("git",["-C",repo,"cat-file","blob",oid],{maxBuffer:30*1024*1024});
    let words=[];
    if(bytesPerRow){
      const body=zlib.gunzipSync(raw);
      if(body.length%bytesPerRow)throw Error("binary input length");
      for(let offset=0;offset<body.length;offset+=bytesPerRow){
        let word="";
        for(let j=0;j<n*(n-1)*(n-2)/6;j++)word+=String((body[offset+(j>>3)]>>(j&7))&1);
        words.push(word);
      }
    }else words=raw.toString("utf8").trim().split(/\s+/);
    const colors=fs.readFileSync(path.join(__dirname,"colours-"+tag+".txt"),"utf8").trim().split(/\s+/);
    if(words.length!==colors.length)throw Error("roster count");
    let checks=0;
    for(let i=0;i<words.length;i++){
      if(regenerate){
        const derived=colourCore(n,words[i],1000000);
        if(derived.status!=="colourable"||derived.colors!==colors[i])throw Error("assignment replay");
      }
      checks+=verifyLift(n,e,words[i],colors[i]).quadruples;
    }
    receipts[e]={oldOrder:n,newOrder:n+2,oldEdges:e,newEdges:e+n*(n-1)/2+n,
      types:words.length,markedCodegree:n,fourSetsChecked:checks};
  }
  const recorded=JSON.parse(fs.readFileSync(path.join(__dirname,"receipt.json"),"utf8"));
  if(JSON.stringify(receipts)!==JSON.stringify(recorded))throw Error("comparison");
  console.log(JSON.stringify(receipts,null,2));
}
