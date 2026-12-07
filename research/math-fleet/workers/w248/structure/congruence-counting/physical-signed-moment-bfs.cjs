'use strict';
function physicalSignedMoments(n,K,maxVertices){
 if(!Number.isSafeInteger(n**4-1))throw Error('modulus pack');
 let bins=1;while(bins<maxVertices*1.35)bins*=2;
 const table=new Uint32Array(bins),mask=bins-1,keys=new Float64Array(maxVertices),counts=new Float64Array(maxVertices);
 const pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d,plus=(a,b)=>a+b>=n?a+b-n:a+b,minus=(a,b)=>a<b?a-b+n:a-b,neg=a=>a?n-a:0;
 let begin=0,end=0,used=0;
 function arrive(key,weight){const high=Math.floor(key/4294967296);let h=(key>>>0)^Math.imul(high,0x9e3779b1);
   h=Math.imul(h^(h>>>16),0x85ebca6b);h=Math.imul(h^(h>>>13),0xc2b2ae35);let slot=(h^(h>>>16))&mask;
   while(table[slot]&&keys[table[slot]-1]!==key)slot=(slot+1)&mask;
   let j=table[slot]-1;if(j<0){if(used>=maxVertices)throw Error('integral volume exceeded');j=used++;keys[j]=key;table[slot]=j+1;}
   if(j>=end){counts[j]+=weight;if(!Number.isSafeInteger(counts[j]))throw Error('word multiplicity limit');}
 }
 arrive(pack(1,0,0,1),1);end=1;const rows=[[0,1,'1','1']];
 for(let r=1;r<=K;r++){
  for(let i=begin;i<end;i++){let k=keys[i],d=k%n;k=(k-d)/n;let c=k%n;k=(k-c)/n;let b=k%n,a=(k-b)/n,w=counts[i];
    arrive(pack(b,neg(a),d,neg(c)),w);arrive(pack(neg(b),a,neg(d),c),w);arrive(pack(a,plus(b,a),c,plus(d,c)),w);arrive(pack(a,minus(b,a),c,minus(d,c)),w);
  }
  begin=end;end=used;let f=0n,s=0n;for(let i=begin;i<end;i++){const w=BigInt(counts[i]);f+=w;s+=w*w;}rows.push([r,end-begin,String(f),String(s)]);
 }
 return {n,seen:used,rows};
}

module.exports={physicalSignedMoments};
