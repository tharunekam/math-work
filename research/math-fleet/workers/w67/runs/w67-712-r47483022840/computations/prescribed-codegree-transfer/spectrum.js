"use strict";
function check(input){
 const pc=x=>x.toString(2).replace(/0/g,"").length,sub=(n,k)=>Array.from({length:1<<n},(_,i)=>i).filter(v=>pc(v)===k);
 function lex(n){const t=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)t.push(1<<a|1<<b|1<<c);return t;}
 const q=(n,F)=>{let scan=0;for(let Q of sub(n,4)){if(F.filter(t=>(t&Q)===t).length===4)throw Error("ordinary tetrahedron");scan++;}return scan};
 function oldFlags(E){let count=0,min=20;for(let v=0;v<8;v++)for(const X of sub(8,4))if(!(X>>v&1)){const f=E.filter(t=>(t>>v&1)&&((t&~(1<<v)&~X)===0)).length;if(!f)throw Error("independent link");min=Math.min(min,f);count++;}return {count,min};}
 let upper={},independentScans=0,stageScans=0,minWithin=20;
 for(const [n,e,R] of [[8,36,input.E36],[10,74,input.E74],[10,75,input.E75]]){
   const T=lex(n),P=sub(n,2),hist={};let quad=0;
   for(const w of R){const F=T.filter((_,i)=>w[i]==="1");if(F.length!==e)throw Error("word count");quad+=q(n,F);
     for(const p of P){const d=F.filter(t=>(p&t)===p).length;hist[d]=(hist[d]||0)+1}if(n===8){const h=oldFlags(F);independentScans+=h.count;minWithin=Math.min(minWithin,h.min);}}
   upper[n+"/"+e]={types:R.length,quad,pairHistogram:hist};
 }
 for(const s of input.registeredE36){const w=BigInt(s),F=lex(8).filter((_,i)=>Boolean((w>>BigInt(i))&1n));q(8,F);stageScans+=oldFlags(F).count;}
 const witnesses={};for(const [c,F] of Object.entries(input.witnesses)){if(new Set(F).size!==F.length||F.filter(t=>(t&3)===3).length!==+c)throw Error("wrong marked example");witnesses[c]={edges:F.length,codegree:+c,quadruples:q(10,F)};}
 const options=[0,1,2,3].map(ell=>({ell,oldEdges:33+ell,minimumRootDegree:10+ell,vertexCoverCap:21-((7-ell)*(6-ell)/2)}));
 if(independentScans!==1680||stageScans!==1680||upper["10/75"].pairHistogram[7]||upper["10/74"].pairHistogram[7]!==226)throw Error("coverage");
 return {upper,independentScans,stageScans,minWithin,witnesses,options};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(check(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"))),null,2));
