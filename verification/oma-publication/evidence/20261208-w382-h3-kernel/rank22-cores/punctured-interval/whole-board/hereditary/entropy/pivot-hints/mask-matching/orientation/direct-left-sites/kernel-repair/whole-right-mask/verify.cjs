"use strict";
const fs=require("node:fs");
const source=fs.readFileSync(process.argv[2],"utf8");
const entries=Array.from(source.matchAll(/checkedHints ⟨(\d+), \d+, 0x[0-9a-f]+⟩ \(by decide \+kernel\)/g),m=>BigInt(m[1]));
const bound=(1n<<45n)-1n;
let stepMasks=0,siteComparisons=0,kept=0,xor=0n;
for(const entry of entries){
  const word=entry&bound;
  let blocked=0n;
  for(let d=1n;d<=29n;d++){
    const a=word<<d,b=word<<(2n*d),c=word<<(3n*d);
    const x=word>>d,y=word>>(2n*d),z=word>>(3n*d);
    blocked|=(x&y&z)|(a&x&y)|(b&a&x)|(c&b&a);stepMasks++;
  }
  for(let j=45;j<90;j++){
    let previouslyOpen=true;
    for(let d=1;3*d<=j;d++){
      if([1,2,3].every(t=>!!(word&(1n<<BigInt(j-t*d))))){previouslyOpen=false;break;}
    }
    const open=!(blocked&(1n<<BigInt(j)));
    if(open!==previouslyOpen)throw Error("different physical availability for "+entry+" at "+j);
    siteComparisons++;if(open)kept++;
  }
  xor^=blocked;
}
if(entries.length!==1983||stepMasks!==57507||siteComparisons!==89235||kept!==57701)throw Error("physical count changed");
console.log(JSON.stringify({cores:entries.length,step_masks:stepMasks,site_comparisons:siteComparisons,kept,xor_masks:xor.toString(16)}));
