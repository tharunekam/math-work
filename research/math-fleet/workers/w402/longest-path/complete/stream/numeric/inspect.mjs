import {readFileSync} from 'node:fs';
import {unpackWire} from '../../direct/packed/wire.mjs';
import {expandBank} from '../../direct/packed/permutations.mjs';
import {verifyDirect} from '../../direct/verify.mjs';
import {mapRank,rotations,recoverRoute,nextPaths,endpointCode,endpointDecode} from './conditioned.mjs';

export function inspectNumeric(order,raw,bank,walk){
  const rows=[], masks={inside:0,outside:0},copy={identity:0, reverse:0,rank:0},hist=[new Map(),new Map(),new Map(),new Map()];
  const tally=(row,lane,v)=>{v=BigInt(v);row.push([lane,v]);const x=lane===0?Number(v):(v+1n).toString(2).length-1;hist[lane].set(x,(hist[lane].get(x)??0)+1);};
  let largest=0,maxRoute=0,zero=0;
  function reuse(i,j,src,sm,dst,dm,actual){
    const row=[];tally(row,0,23);const delta=i-1-j;tally(row,1,j<=delta?2*j:2*delta+1);
    const same=(a,b)=>a.length===b.length && a.every((v,k)=>v===b[k]);
    const identity=src.map((_,k)=>k), reversal=identity.map(k=>k<order?order-1-k:k);
    function valid(image){return image.every((u,k)=>u<dst.length && (!(sm&(1<<k)) || Boolean(dm&(1<<u))) &&
      src.every((_,l)=>!(src[k]&(1<<l)) || Boolean(dst[u]&(1<<image[l]))));}
    let code;
    if(valid(identity)){copy.identity++;code=0n;}
    else if(valid(reversal)){copy.reverse++;code=1n;}
    else{
      copy.rank++;const data=mapRank(order,src,sm,dst,dm,actual);
      const check=mapRank(order,src,sm,dst,dm,null,data.code);
      if(!same(check.assigned,actual)||!valid(check.assigned))throw Error('map did not reconstruct');
      code=data.code+2n;
    }
    largest=Math.max(largest,code.toString(2).length);if(code===0n)zero++;
    tally(row,2,code);rows.push(row);
  }
  function pivot(i,u,g,marks,paths){
    const row=[],codes=[];
    if(paths.length && u<order){
      const r=endpointCode(g,order,u),p=endpointDecode(g,order,u,r);
      if(!(p[0]===u||p[order-1]===u)||new Set(p).size!==order||p.some((v,i)=>i>0&&!(g[v]&(1<<p[i-1]))))throw Error("endpoint reconstruction");
      codes.push(r);maxRoute=Math.max(maxRoute,r.toString(2).length);masks.inside++;
    }else if(paths.length){const need=new Map(), akey=p=>p.join(',');
      for(const p of paths){const key=akey(p);need.set(key,null);}
      rotations(g,order,512,(p,route)=>{
        const key=akey(p);if(need.has(key)&&need.get(key)===null)need.set(key,route);
        return [...need.values()].every(v=>v!==null);
      });
      for(const p of paths){let r=need.get(akey(p));if(r===null)throw Error('missing assigned endpoint');
        const got=recoverRoute(g,order,r);if(akey(got)!==akey(p))throw Error('path mismatch');codes.push(r);maxRoute=Math.max(maxRoute,r.toString(2).length);}
      masks[u<order?'inside':'outside']++;
    }
    tally(row,0,u+(codes.length>1?50:codes.length?(u<order&&codes[0]===0n?75:26):2));
    if(codes.length>1)tally(row,3,codes.length);
    for(const r of codes)if(!(u<order&&r===0n))tally(row,3,r);rows.push(row);
  }
  const result=walk(order,raw,bank,{reuse,pivot});
  if(rows.length!==result.nodes)throw Error('missing instruction');
  let bits=0;for(const [lane,h] of hist.entries()){
   const c=[...h.values()].sort((a,b)=>a-b);if(c.length===1)bits+=c[0];
   while(c.length>=2){const v=c.shift()+c.shift();bits+=v;let k=0;while(k<c.length&&c[k]<v)k++;c.splice(k,0,v);}
   if(lane)for(const [b,ct]of h)bits+=b*ct;
  }
  return {rows,histogram:hist.map(h=>Object.fromEntries(h)),summary:{...result,bits,rawBytes:Math.ceil(bits/8),largest,maxRoute,zero,copy,masks}};
}

export function inspectOrder(n){
 const tag=String(n).padStart(2,'0');
 const raw=JSON.parse(readFileSync(new URL('../../direct/packed/order'+tag+'.json',import.meta.url)));
 return inspectNumeric(n,unpackWire(Buffer.from(raw.wire,'base64')),expandBank(n,Buffer.from(raw.bank,'base64')),verifyDirect);
}
if(process.argv[1]&&import.meta.url.endsWith('/'+process.argv[1].split(/[\\/]/).pop())){
 console.log(JSON.stringify(Array.from({length:19},(_,i)=>inspectOrder(i+3).summary),null,2));
}
