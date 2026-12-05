#!/usr/bin/env node
import {createHash} from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
function orderedGrid(p){const F=[0n,1n];for(let i=2;i<=320;i++)F.push(F[i-1]+F[i-2]);const seen=new Set,old=[],extra=[];
 function append(smax,tmax,dst){for(let s=2;s<=smax;s++)for(let t=2;t<=tmax;t++){const parity=Number(F[s]%2n+F[t]%2n);if(!parity||parity%2===p)continue;const v=F[s]+F[t]**2n;if(!seen.has(v)){seen.add(v);dst.push(v);}}}
 append(214,108,old);append(320,164,extra);let state=(714309+17*p)>>>0;
 for(let i=extra.length-1;i>0;i--){state=(Math.imul(1664525,state)+1013904223)>>>0;let j=state%(i+1);[extra[i],extra[j]]=[extra[j],extra[i]];}
 return {V:old.concat(extra),old:old.length};}

function rowProduct(V,i){let slots=[],part=1n,used=0;
 function add(x){let k=0;while(slots[k]!==undefined){x*=slots[k];slots[k]=undefined;k++;}slots[k]=x;}
 for(let j=0;j<i;j++){let z=V[i]-V[j];if(z<0n)z=-z;part*=z;if(++used===24){add(part);part=1n;used=0;}}
 if(used)add(part);let r=1n;for(let x of slots)if(x!==undefined)r*=x;return r;}
function fastGCD(a,b){if(a<0n)a=-a;if(b<0n)b=-b;if(a<b)[a,b]=[b,a];let sh=BigInt(Math.max(0,a.toString(2).length-50));while(b){if(!sh){while(b)[a,b]=[b,a%b];return a;}let h=a>>sh;while(h<8589934592n&&sh){sh-=sh>=16n?16n:sh;h=a>>sh;}if(!sh)continue;let x=Number(h),y=Number(b>>sh),A=1,B=0,C=0,D=1,k=0;while(y>=8192){const q=Math.floor(x/y);if(!q||Math.max(Math.abs(A-q*C),Math.abs(B-q*D))>=2097152)break;[x,y]=[y,x-q*y];[A,B,C,D]=[C,D,A-q*C,B-q*D];k++;}if(k<2){[a,b]=[b,a%b];continue;}let u=BigInt(A)*a+BigInt(B)*b,v=BigInt(C)*a+BigInt(D)*b;if(u<0n)u=-u;if(v<0n)v=-v;if(u<v)[u,v]=[v,u];if(u>=a||v>=b)[a,b]=[b,a%b];else[a,b]=[u,v];}return a;}

const directory=path.dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(path.join(directory,name),"utf8"));
const [kind,parity,lo,hi]=process.argv.slice(2),p=Number(parity),first=Number(lo),end=Number(hi);
if(!["compact","main"].includes(kind)||![0,1].includes(p))throw Error("expected domain, parity, first row and last-exclusive row");
const raw=orderedGrid(p),w=read("weight11-extended-covers.json").windows.find(x=>x.parity===p&&x.prefix>4608);
const rejected=new Set(w.discarded),V=kind==="main"?raw.V.filter((_,i)=>!rejected.has(i)):raw.V.slice(0,raw.old);
if(!Number.isInteger(first)||!Number.isInteger(end)||first<0||first>=end||end>V.length)throw Error("bad interval");
const X=BigInt(read("weight11-accepted-cofactors.json")[p][kind]),parts=[];
for(let a=first;a<end;a+=350){
    const b=Math.min(a+350,end);let h=1n;
    for(let i=a;i<b;i++)h=h*(rowProduct(V,i)%X)%X;
    if(fastGCD(h,X)!==1n)throw Error("nonunit row interval "+a);
    const digest=createHash("sha256").update(h.toString(16),"ascii").digest("hex");
    parts.push({first:a,end:b,pairs:(b*(b-1)-a*(a-1))/2,gcd:"1",hex_product_sha256:digest});
}
console.log(JSON.stringify({p,domain:kind,rows:V.length,modulus_bits:X.toString(2).length,first,end,parts}));
