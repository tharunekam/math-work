#!/usr/bin/env node
import fs from "node:fs";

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
function range(P,p,start,end){const {V,old}=orderedGrid(p),X=BigInt(P[p].X);end=Math.min(end,V.length-old);if(start<0||start>=end)throw Error("range outside grid");let acc=1n,pairs=0;
 for(let k=start;k<end;k++){const i=k+old;acc=acc*(rowProduct(V,i)%X)%X;pairs+=i;}
 return {parity:p,start,end,old,count:V.length,pairs,support:String(fastGCD(X,acc))};}


const [input,parity,start,end]=process.argv.slice(2);
if(![parity,start,end].every(x=>/^[0-9]+$/.test(x||"")))throw Error("usage: input parity start end");
const data=JSON.parse(fs.readFileSync(input,"utf8"));
console.log(JSON.stringify(range(data,Number(parity),Number(start),Number(end))));
