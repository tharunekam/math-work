#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {prepare, validate} from "./optimize-weighted-groups.mjs";

import { refined } from "./refine-weighted-groups.mjs";

function orderedGrid(p){const F=[0n,1n];for(let i=2;i<=320;i++)F.push(F[i-1]+F[i-2]);const seen=new Set,old=[],extra=[];
 function append(smax,tmax,dst){for(let s=2;s<=smax;s++)for(let t=2;t<=tmax;t++){const parity=Number(F[s]%2n+F[t]%2n);if(!parity||parity%2===p)continue;const v=F[s]+F[t]**2n;if(!seen.has(v)){seen.add(v);dst.push(v);}}}
 append(214,108,old);append(320,164,extra);let state=(714309+17*p)>>>0;
 for(let i=extra.length-1;i>0;i--){state=(Math.imul(1664525,state)+1013904223)>>>0;let j=state%(i+1);[extra[i],extra[j]]=[extra[j],extra[i]];}
 return {V:old.concat(extra),old:old.length};}

const directory=path.dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(path.join(directory,name),"utf8"));
const [conductor,parity,startText,endText]=process.argv.slice(2);
const number=Number(conductor),p=Number(parity),start=Number(startText??0),end=Number(endText??105);
if(!Number.isInteger(number)||![0,1].includes(p)||start<0||end>105||start>=end)throw Error("expected M parity [first last-exclusive]");
const model=read("weight11-hard-sector-input.json")[p+"-"+number];
if(!model||model.M!==number||model.p!==p)throw Error("missing exact conductor");
const window=read("weight11-extended-covers.json").windows.find(a=>a.parity===p&&a.prefix>4608);
const raw=orderedGrid(p),discard=new Set(window.discarded);
const V=raw.V.slice(0,raw.old+window.prefix).filter((_,i)=>!discard.has(i));
if(V.length!==window.samples)throw Error("window size");
const tabs=prepare(V,model.ps,model.w);
const branches=[];
for(let i=start;i<end;i++){
 const fixed={3:Math.floor(i/35),5:Math.floor(i/7)%5,7:i%7};
 const result=refined(tabs,fixed,{fallback:[11,13,17,19,23]});
 if(!result.ok)throw Error("open branch "+JSON.stringify(fixed));
 branches.push(result);
 console.error("verified",p,number,i+1,"of",end,result.nodes,"nodes");
}
console.log(JSON.stringify({p,M:number,start,end,samples:V.length,explicit:model.ps.length,wildcards:model.w,self_tests:validate(),method:"refined-groups",branches}));
