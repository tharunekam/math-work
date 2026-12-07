"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {readRows}=require("../rank-six-prefix36-inputs/decode.cjs");
function examine34(rows,model,start,end){const out={start,end:Math.min(end,rows.length),total:rows.length,over:[],weak:[],forced:[],calls:0,frequency:{}},T=1n<<102n;for(let i=start;i<out.end;i++){const row=rows[i];let a=4194304n,b=4196191n;for(const z of row){const q=BigInt(z);a*=q+1n;b*=q}if(a>=b){out.over.push(i);continue}a*=(T+1n)**7n;b*=T**7n;if(a>=b){out.weak.push(i);continue}const lower=(b-a)*10n**26n/b;let found=false;for(let k=51;k<=82;k++){const upper=model.bound(row,(1n<<BigInt(k))-1n).upper;out.calls++;if(upper<lower){out.forced.push({i,cutPower:k,lower:String(lower),upper:String(upper)});out.frequency[k]=(out.frequency[k]||0)+1;found=true;break}}if(!found)out.weak.push(i)}return out}
const raw=fs.readFileSync(path.join(__dirname,"../wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
assert.equal(raw.split("const rFloor=1n<<48n").length,2);
const src=raw.replace("const rFloor=1n<<48n","const rFloor=1n<<51n");
const model=Function(src+"\nreturn makeWideTail")()({rank:6,minRRoot:2**56});
const rows=readRows().filter(r=>r.length===34);
let k=0,over=0,weak=0,forced=0;const frequency={};
for(const name of fs.readdirSync(__dirname).filter(x=>/^range-\d+\.json$/.test(x)).sort()){
 const r=JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));assert.equal(r.start,k);k=r.end;
 assert.deepEqual(examine34(rows,model,r.start,r.end),r);over+=r.over.length;weak+=r.weak.length;forced+=r.forced.length;
 for(const [power,n] of Object.entries(r.frequency))frequency[power]=(frequency[power]||0)+n;
}
if(process.argv.includes("--complete"))assert.equal(k,rows.length);
console.log(JSON.stringify({checked:k,total:rows.length,over,weak,forced,frequency},null,2));
