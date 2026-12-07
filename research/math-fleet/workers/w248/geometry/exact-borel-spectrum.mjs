import {prepareBorel,finiteDirections} from "./borel-chart-kernel.mjs";

// The only inputs are modulus and halfword distance cutoff; no diameter or coefficients.
export function exactSpectrum(n,M,progress) {
 const oracle=prepareBorel(n,[1,0,0,1],M),g=oracle.g,mod=v=>(v%n+n)%n;
 const encode=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 const canonical=(a,b,c,d)=>Math.min(encode(a,b,c,d),encode(mod(-a),mod(-b),mod(-c),mod(-d)));
 function unpack(z){const d=z%n;z=(z-d)/n;const c=z%n;z=(z-c)/n;const b=z%n;return [(z-b)/n,b,c,d];}
 function neighbors(key){const [a,b,c,d]=unpack(key);return [canonical(a,mod(a+b),c,mod(c+d)),canonical(a,mod(b-a),c,mod(d-c)),canonical(b,mod(-a),d,mod(-c))];}
 const pHist=Array(M+1).fill(0),shell=new Map(),seen=new Set();let charts=0,pairs=0;
 const pos=Array(n).fill(-1),rot=Array(n).fill(-1),pureIndex=new Map();
 function remember(key,arr,k,h){if(h<=M)arr[k]=h;else {if(!pureIndex.has(key))pureIndex.set(key,[]);pureIndex.get(key).push([arr,k]);}}
 for(const A of finiteDirections(g)){
  const [a,b,c,d]=A,id=g.index[mod(a)*n+mod(c)],mirror=g.index[mod(a)*n+mod(-c)];
  if(seen.has(id))continue;if(seen.has(mirror))throw Error("overlap");seen.add(id);seen.add(mirror);
  const orbit=id===mirror?1:2,z=oracle.query(A);pairs+=z.pairs;charts++;
  for(let j=0;j<g.canonical.length;j++){const u=g.canonical[j],inv=g.inverse[u],v=mod(a*inv),w=mod(c*inv);
   for(let k=0;k<n;k++){
    const h=z.out[j*n+k],y=mod(a*k+b*u),t=mod(c*k+d*u);
    if(h<=M)pHist[h]+=orbit;else{
     const key=canonical(v,y,w,t);if(shell.has(key))throw Error("double-counted tail");shell.set(key,0);
     if(orbit===2){const other=canonical(v,mod(-y),mod(-w),t);if(shell.has(other))throw Error("overlapping mirrored tail");shell.set(other,0);}
    }
    if(j===0&&id===g.index[n])remember(canonical(1,k,0,1),pos,k,h);
    if(j===0&&id===g.index[1])remember(canonical(0,mod(-1),1,k),rot,k,h);
   }
  }
  if(progress&&charts%50===0)progress(charts,shell.size);
 }
 if(seen.size!==g.repr.length)throw Error("missed projective line");
 let frontier=[];for(const key of shell.keys())if(neighbors(key).some(y=>!shell.has(y)))frontier.push(key);
 const initial=frontier.length,remaining=shell.size;
 for(const x of frontier)shell.set(x,M+1);
 for(let h=M+1;frontier.length;h++){pHist[h]=frontier.length;const next=[];
  for(const x of frontier){const saved=pureIndex.get(x);if(saved)for(const [arr,k]of saved)arr[k]=h;
   for(const y of neighbors(x))if(shell.get(y)===0){shell.set(y,h+1);next.push(y);}
  }frontier=next;
 }
 const covered=pHist.reduce((a,b)=>a+b,0),expected=g.repr.length*g.canonical.length*n;
 if(covered!==expected||pos.includes(-1)||rot.includes(-1))throw Error("unclassified tail");
 const signed=pHist.map(v=>2*v);for(let k=0;k<n;k++){signed[pos[k]]--;const j=rot[k]+1;signed[j]=(signed[j]??0)+1;}
 while(signed.at(-1)===0)signed.pop();
 if(signed.reduce((a,b)=>a+b,0)!==2*expected||signed[0]!==1)throw Error("signed lifting error");
 return {n,M,charts,enumeratedHalfwordPairs:pairs,group:2*expected,tail:remaining,firstTail:initial,projective:pHist,signed,translation:pos,rotated:rot};
}