"use strict";
const {readFileSync}=require("node:fs");
const {join}=require("node:path");
const {gunzipSync}=require("node:zlib");
const {createHash}=require("node:crypto");
const {strict:assert}=require("node:assert");
const fsname=f=>join(__dirname,f);
function gitBlob(s){return createHash("sha1").update("blob "+Buffer.byteLength(s)+"\0").update(s).digest("hex");}
function decode(s,n){let w=BigInt("0x"+s),k=0n;const core=[],link=Array(n).fill(0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++,k++)if(w>>k&1n)core.push(1<<i|1<<j|1<<l);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,k++)if(w>>k&1n){link[i]|=1<<j;link[j]|=1<<i;}
 assert.equal(w>>k,0n);return {n,link,core:core.sort((a,b)=>a-b)};}
function read(stage,n,oid){const v=gunzipSync(readFileSync(fsname("E"+stage+".hex.gz"))).toString("ascii");assert.equal(gitBlob(v),oid);return v.trim().split("\n").map(s=>decode(s,n));}
const primary=require("./restore.js"),summ=x=>({parents:x.parents,linkChoices:x.linkChoices,nodes:x.nodes,labelled:x.labelled,types:x.types.length}),pack=a=>a.map(primary.packMarked).sort().join("\n")+"\n";
const e169=read(169,11,"50c1302da59df56c99a3bfdcb13c26e0e023d6a0"),e215=read(215,12,"523e5fd061ede81f930ee8ca49efc2bfd5ed8f11");
const E=JSON.parse(readFileSync(fsname("chain-receipt.json"),"utf8"));assert.equal(e169.length,3472);assert.equal(e215.length,158);
const expand=primary.restore(e169,215,174,[41,42,43,44,45,46]);assert.deepEqual(summ(expand),E.low);const known=new Set(e215.map(primary.packMarked));for(const t of expand.types)assert(known.has(primary.packMarked(t)));
const x=primary.restore(e215,268,218);assert.deepEqual(summ(x),E.e268);assert.equal(pack(x.types),readFileSync(fsname("E268-via215.hex"),"utf8"));
const source=readFileSync(fsname("restore.js"),"utf8"),cut="Number(linkDegrees[i] + newNeighbor(i) > restoredLinkDegree)";assert.equal(source.split(cut).length,2);
const tieFree=Function(source.slice(0,source.lastIndexOf("module.exports")).replace(cut,"0")+";return restore")();
const y=tieFree(x.types,330,272,[58,59,60,61]);assert.deepEqual(summ(y),E.e330);
assert.equal(y.types.length,0);console.log(JSON.stringify(E));
