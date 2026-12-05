'use strict';

function cyclic33Catalog() {
 const dif=new Int32Array(33),cross=new Int32Array(33),unit=[];let k=0;for(let i=1;i<=16;i++)if(i!==11){dif[i]=dif[33-i]=1<<k;k++;}k=0;for(let i=1;i<=32;i++)if(i%11)cross[i]=1<<k++;
 for(let i=1;i<33;i++)if(i%3&&i%11)unit.push(i);
 const types={},stats={};
 for(const [na,nb] of [[1,5],[3,3],[4,2]]){const C=new Map(),A=[0],B=[];let examined=0;
  function aa(pos,M){if(A.length===na){bb(0,M,0,0);return;}for(let x=pos;x+na-A.length<=33;x++){let m=M,ok=true;for(const a of A){const s=dif[x-a];if(!s||(m&s)){ok=false;break;}m|=s;}if(ok){A.push(x);aa(x+1,m);A.pop();}}}
  function bb(pos,mA,mB,mC){if(B.length===nb){examined++;const key=(mA<<15)|mB;let zs=C.get(key);if(!zs){zs=new Map();C.set(key,zs);}if(!zs.has(mC))zs.set(mC,{a:mA,b:mB,c:mC,A:A.slice(),B:B.slice()});return;}
   for(let x=pos;x+nb-B.length<=33;x++){let a=mB,b=mC,ok=true;for(const y of B){const d=dif[x-y];if(!d||(a&d)){ok=false;break;}a|=d;}if(!ok)continue;for(const y of A){const d=cross[(x-y+33)%33];if(!d||(b&d)){ok=false;break;}b|=d;}if(ok){B.push(x);bb(x+1,mA,a,b);B.pop();}}
  }aa(1,0);const out=[];for(const z of C.values())for(const row of z.values())out.push(row);
  if(na===1){const canon=new Map();for(const row of out){let best=null;for(const v of unit)for(const s of [0,11,22]){const z=row.B.map(x=>(v*x+s)%33).sort((a,b)=>a-b).join(',');if(best===null||z<best)best=z;}if(!canon.has(best))canon.set(best,row);}types[na]=[...canon.values()];}else types[na]=out;
  stats[na]={occurrences:examined,masks:out.length,kept:types[na].length};
 }
 return {types,stats};
}

function solveCyclic33(cat) {
 const aa=32767,cc=1073741823,C4=new Map(),found=[];for(const w of cat.types[4]){const k=(w.a<<15)|w.b;if(!C4.has(k))C4.set(k,new Map());C4.get(k).set(w.c,w);}
 let b3choices=0,b4choices=0,probes=0,tests=0;
 for(const x of cat.types[1]){const s3=cat.types[3].filter(y=>!(y.b&x.b)&&!(y.c&x.c)),s4=cat.types[4].filter(y=>!(y.b&x.b)&&!(y.c&x.c));b3choices+=s3.length;b4choices+=s4.length;
  for(const y of s3){const b=x.b|y.b,c=x.c|y.c;for(const z of s4){tests++;if((z.a&y.a)||(z.b&b)||(z.c&c))continue;probes++;const k=((aa^z.a^y.a)<<15)|(aa^z.b^b);const w=C4.get(k)?.get(cc^z.c^c);if(w){found.push([x,y,z,w]);}}}
 }return {representatives:cat.types[1].length,b3choices,b4choices,tests,probes,found};
}

const catalog=cyclic33Catalog(),out=solveCyclic33(catalog);
console.log(JSON.stringify({blockTypeCensus:catalog.stats,firstBlockRepresentatives:out.representatives,admissibleSecondChoices:out.b3choices,admissibleThirdChoices:out.b4choices,pairTests:out.tests,complementLookups:out.probes,designs:out.found.length},null,2));
