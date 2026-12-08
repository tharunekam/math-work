"use strict";
function cube(n){let a=0n,b=1n;while(b**3n<=n)b*=2n;while(b-a>1n){const m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;}
function enhanced37(starts,stop=32){
 if(starts.length!==8||starts.some(e=>!Number.isSafeInteger(e)||e<1||e>stop)||!Number.isSafeInteger(stop)||stop<1)throw Error("tail bound");
 const P=[7n,11n,13n,17n,19n,23n,29n,31n],levels=Array(8).fill(0n),scale=1n<<96n;
 const power=[];for(let e=1;e<=stop+1;e++){const n=37n**BigInt(e);power[e]=[n,cube(n)];}
 function ceiling(n,d){return (n+d-1n)/d;}
 for(let mask=1;mask<256;mask++){const S=P.filter((_,i)=>mask&1<<i),k=S.length,D=S.reduce((x,y)=>x*y,1n),phi=S.reduce((x,y)=>x*(y-1n),1n);
  for(let e=starts[k-1];e<=stop+1;e++){const [n,w]=power[e],tail=e===stop+1;
   for(const m of [1n,3n]){const rawN=740n+252n*n*phi*(m===3n?2n:1n),rawD=370n*n;
    const rawB=BigInt((2n*m*D*n+1n).toString(2).length-1);let num=rawN,den=rawD*rawB;
    for(let j=-20;j<=36;j++){const sn=j>=0?1n<<BigInt(j):1n,sd=j<0?1n<<BigInt(-j):1n;
     const b=BigInt((2n*m*D*n*n*sn/(3n*sd)).toString(2).length-1);if(b<1n)continue;
     const cn=rawN*sd>=sn*rawD*b?rawN:sn,cd=rawN*sd>=sn*rawD*b?rawD*b:sd;
     if(cn*den<num*cd){num=cn;den=cd;}}
    let small=0n;if(tail||2n*m*D<=7n*(w+1n))small=tail?ceiling(scale*63n,16n*m*D*w*w):ceiling(scale*7n,2n*m*D*w*w);
    const large=tail?ceiling(scale*72n*num,5n*den*w):ceiling(scale*48n*num,5n*den*w);
    levels[k-1]+=small+large;
   }
  }
 }return {starts,stop,scale:String(scale),levels:levels.map(String),total:String(levels.reduce((a,b)=>a+b,0n))};
}
module.exports={enhanced37};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const budget=read("all-eight-links-to-37.json"),rows=read("mixed-37-exponent-frontier.json");
 for(const row of rows){
  const {survivor_numerator,survivor_denominator,...expected}=row;
  const actual=enhanced37(row.starts,row.stop);
  if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("layer replay");
  const den=BigInt(budget.denominator),num=BigInt(budget.all_links.pure_tower_minimum_num),scale=BigInt(actual.scale);
  if(String(den*scale)!==survivor_denominator||String(num*scale-den*BigInt(actual.total))!==survivor_numerator||BigInt(survivor_numerator)<=0n)throw Error("survivor margin");
  console.log(row.starts.join(","),survivor_numerator+"/"+survivor_denominator);
 }
}
