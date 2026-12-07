import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import {contactEquations, recoverContactDiagram} from './wide-contact.mjs';

const read=p=>JSON.parse(fs.readFileSync(p));
const [inputDir, output, beginArg, endArg, capArg, mode='original']=process.argv.slice(2);
const begin=Number(beginArg), end=Number(endArg), cap=Number(capArg);
const minSide=4, maxSide=Math.ceil(Math.sqrt(cap*(cap+1)*(cap+2)/3));
const geometry=read(path.join(inputDir,'topology-representatives.json'));
const archive=path.join(inputDir,'orientation-results'), spectra=new Map();
if(mode==='deformed'){
  for(const n of fs.readdirSync(archive).filter(n=>/^physical-\d+-.*json.gz$/.test(n))){
    const startSide=Number(n.split('-')[1]);
    for(const [rep,bits] of JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(archive,n))))){
      if(rep<begin||rep>=end)continue;
      if(!spectra.has(rep)) spectra.set(rep,new Map());
      spectra.get(rep).set(bits,startSide);
    }
  }
}
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
const lcm=(a,b)=>a/gcd(a,b)*b;
const seen=new Set();const out=fs.createWriteStream(output);
const stats={geometries:0,balanced:0,nonconstant:0,geometric_tests:0,passed:0,unique:0,certified_seed_signs:0,max_label:cap,min_side:minSide,max_side:maxSide,begin,end,mode};
for(let r=begin;r<Math.min(end,geometry.length);r++){
  const [,blob,,old,tiles]=geometry[r], poses=tiles.map(t=>t.slice(1)), n=poses.length;
  const candidates=mode==='deformed'?(spectra.get(r)??new Map()):new Map([[tiles.reduce((v,t,i)=>t[3]>t[4]?v+(1n<<BigInt(i)):v,0n).toString(16),old]]);
  if(!candidates.size)continue;
  const x=contactEquations(poses,old);stats.geometries++;
  if(x.boundary[n]!==x.det)continue;
  stats.balanced++;
  const d=2n*x.det, period=x.short.reduce((p,row)=>lcm(p,d/gcd(d,row[n])),1n);
  if(period>BigInt(maxSide))continue;
  const step=Number(period),slope=x.short.map(row=>Number(row[n]*period/d));stats.nonconstant++;
  const y=contactEquations(poses.map(([a,b,w,h])=>[b,a,h,w]),old);
  for(const [bits,seed] of candidates){
    const word=BigInt('0x'+bits);
    const signs=tiles.map((_,i)=>((word>>BigInt(i))&1n)?1n:-1n);
    const base=x.short.map(row=>{
      const v=row[n]*BigInt(seed)-x.det+signs.reduce((s,e,j)=>s+e*row[j],0n);
      if(v%d)throw Error('nonintegral seed');return Number(v/d);
    });
    stats.certified_seed_signs++;
    for(let t=Math.ceil((minSide-seed)/step);seed+t*step<=maxSide;t++){
      const side=seed+t*step;
      if(side%2||t===0)continue;
      const ids=base.map((k,i)=>k+slope[i]*t);
      if(ids.some(k=>k<1||k>cap)||new Set(ids).size!==n)continue;
      if(ids.reduce((a,k)=>a+k*(k+1),0)!==side*side)continue;
      const mask=ids.reduce((m,k)=>m|1n<<BigInt(k-1),0n).toString(16);
      if(seen.has(mask))continue;
      stats.geometric_tests++;
      const board=recoverContactDiagram(poses,old,side,ids,x,y);
      if(!board||board.some((p,j)=>BigInt(p[3]-p[4])!==signs[j]))continue;
      stats.passed++;seen.add(mask);
      out.write(JSON.stringify([mask,side,r,bits,seed,step,blob])+'\n');
    }
  }
}
stats.unique=seen.size;
out.end();fs.writeFileSync(output+'.json',JSON.stringify(stats,null,2)+'\n');console.log(stats);
