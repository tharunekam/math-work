#!/usr/bin/env node
"use strict";
const {areaCandidates,admitsAxisSchedule}=require("../n51-cpsat/enumerate-oblong-donors-36-39.js");
const fs=require("node:fs"),path=require("node:path"),child=require("node:child_process");
const base=path.join(__dirname,"../n51-cpsat");
const parents=[5,6,9,11,17,18,19,30,37,38];
const smaller=[5,6,9,11,17,18,19,30];
const precomputed=JSON.parse(fs.readFileSync(path.join(base,"oblong-refinements-36-39.json"),"utf8")).parents;
const small=JSON.parse(child.execFileSync(process.execPath,[path.join(base,"enumerate-oblong-donors-36-39.js"),...smaller.map(String)],{encoding:"utf8"}));
const records=new Map([...precomputed,...small].map(p=>[p.parent,p]));
const mask=labels=>labels.reduce((m,k)=>m|1n<<BigInt(k-1),0n);
let occupied=[0n];
const options=[];
for(const k of parents){
  const candidates=[mask([k]),...records.get(k).donors.map(d=>BigInt(d.mask))];
  options.push([k,candidates.length]);
  const next=new Set();
  for(const used of occupied)for(const piece of candidates)if(!(used&piece))next.add(used|piece);
  occupied=[...next];
}
if(occupied.length!==1||occupied[0]!==mask(parents))throw Error("Unexpected macro inventory");
const area=areaCandidates(47).filter(labels=>labels.at(-1)<=39&&!(occupied[0]&mask(labels))&&
  labels.at(-1)+labels.at(-2)<=48);
const eligible=area.filter(labels=>admitsAxisSchedule(47,48,labels).possible);
if(eligible.length!==1||mask(eligible[0])!==0x13032c3n)throw Error("Unexpected 47-donor projection");
const anchor=JSON.parse(fs.readFileSync(path.join(__dirname,"N39-reoriented-anchor-86.json"),"utf8"));
const certificate=JSON.parse(fs.readFileSync(path.join(__dirname,"N39-anchor86-complement-receipt.json"),"utf8"));
if(!anchor||!certificate.square.complete||certificate.square.solution||
  certificate.pieces.some(p=>!p.complete||p.solution))throw Error("Incomplete residual observation");
console.log(JSON.stringify({parents,options,lowerSlotInventories:occupied.length,areaAndPairCandidates47:area.length,
  singleProjected47:eligible[0],anchorMask:"0x"+(occupied[0]|mask(eligible[0])).toString(16),
  residualFullNodes:certificate.square.calls,smallBoardNodes:certificate.smallBoardNodes,
  areaPartitions:certificate.area.partitions},null,2));
