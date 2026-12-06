import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {integerSquareRoot} from './verify.mjs';
import {markedInputs} from './coefficient-incidences.mjs';

function transposeSearch(fresh,previous,heights){
  const cs=[...fresh,...previous].map(BigInt),count=cs.length;
  if(new Set(cs.map(String)).size!==count||new Set(heights.map(String)).size!==heights.length)throw Error('Repeated coefficient or height');
  const bitRows=[],low=new Uint32Array(count),high=new Uint32Array(count),next=new Uint32Array(count);
  let size=1;while(size<2*count)size*=2;
  const keyTable=new Uint32Array(size),heads=new Uint32Array(size),mask=size-1;
  let nextPrime=1009,comparisons=0,exactCandidates=0,incidences=0;
  const models=new Map,rawHitCounts=new Map;
  function primeRow(index){
    while(bitRows.length<=index){
      let p=nextPrime;
      for(;;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)break;}
      nextPrime=p+2;
      const sq=new Uint8Array(p),forbidden=new Uint8Array(p),inverse=new Uint32Array(p),residue=new Uint32Array(count);
      for(let i=1;i<p;i++)sq[i*i%p]=1;
      inverse[1]=1;for(let i=2;i<p;i++)inverse[i]=p-Math.floor(p/i)*inverse[p%i]%p;
      for(let i=0;i<count;i++){const h=Number(cs[i]%BigInt(p));residue[i]=h;if(h)forbidden[p-inverse[h]]=1;}
      bitRows.push({p,sq,forbidden,residue});
    }
    return bitRows[index];
  }
  function find(key){let pos=key&mask;while(heads[pos]&&keyTable[pos]!==key)pos=(pos+1)&mask;return pos;}
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  for(const rawX of heights){
    const x=BigInt(rawX);if(x<=0n)throw Error('Nonpositive transposed input');
    low.fill(0);high.fill(0);heads.fill(0);
    let picked=0;
    for(let index=0;picked<64;index++){
      const row=primeRow(index),h=Number(x%BigInt(row.p));if(row.forbidden[h])continue;
      const word=picked<32?low:high,bit=1<<(picked&31);
      for(let j=0;j<count;j++)if(!row.sq[(1+row.residue[j]*h)%row.p])word[j]|=bit;
      picked++;
    }
    for(let k=0;k<count;k++){const pos=find(low[k]);keyTable[pos]=low[k];next[k]=heads[pos];heads[pos]=k+1;}
    for(let i=0;i<fresh.length;i++){
      const maxJ=count-1;
      for(let j=i+1;j<maxJ;j++){
        comparisons++;
        const pos=find((low[i]^low[j])>>>0),wanted=(high[i]^high[j])>>>0;
        for(let code=heads[pos];code>j+1;code=next[code-1]){
          const k=code-1;if(high[k]!==wanted)continue;exactCandidates++;
          const n=(1n+x*cs[i])*(1n+x*cs[j])*(1n+x*cs[k]),y=integerSquareRoot(n);
          if(y*y!==n)continue;
          incidences++;
          const id=(i*count+j)*count+k;rawHitCounts.set(id,1+(rawHitCounts.get(id)??0));
          const g=gcd(gcd(cs[i],cs[j]),cs[k]),abc=[cs[i]/g,cs[j]/g,cs[k]/g].sort((a,b)=>a<b?-1:1);
          const key=abc.join(',');if(!models.has(key))models.set(key,new Set);
          models.get(key).add(String(g*x));
        }
      }
    }
  }
  const rawHistogram={};for(const n of rawHitCounts.values())rawHistogram[n]=(rawHistogram[n]??0)+1;
  return {models,rawHistogram,comparisons,exactCandidates,incidences,primePool:bitRows.length};
}
function projectMerged(models,inputLimit){
  const initial={},final={H0:0},strong=[];
  for(const [key,prior] of models){
    initial[prior.size]=(initial[prior.size]??0)+1;
    if(prior.size<2)continue;
    const abc=key.split(',').map(BigInt),marks=new Set(markedInputs(abc,inputLimit)),[a,b,c]=abc;
    for(const value of prior){if(BigInt(value)<=BigInt(inputLimit)&&!marks.has(value))throw Error('Lost transposed control');marks.add(value);}
    const M=c-a-b;if(M>0n&&M%(a*b)===0n)marks.add(String(M/(a*b)));
    const exact=[...marks].map(BigInt).sort((a,b)=>a<b?-1:1).map(x=>{
      const n=(1n+a*x)*(1n+b*x)*(1n+c*x),y=integerSquareRoot(n);
      if(y*y!==n)throw Error('Invalid projected input');return [String(x),String(y)];
    });
    final[marks.size]=(final[marks.size]??0)+1;
    if(marks.size>=3)strong.push({abc:abc.map(String),marks:exact});
  }
  delete final.H0;
  return {initial,final,strong};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
  const old=read('../transposed-inputs/coefficients.txt').trim().split(/\s+/);
  const sources=['dense-256-inputs.json','sparse-703-inputs.json'].flatMap(name=>JSON.parse(read(name)).models);
  const extra=[...new Set(sources.flatMap(m=>m.marks.map(pair=>pair[0])))].filter(x=>!old.includes(x)).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const heights=[...new Set([...Array.from({length:10000},(_,i)=>String(i+1)),...sources.flatMap(m=>m.abc)])]
    .sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const {models,...scan}=transposeSearch(extra,old,heights);
  console.log(JSON.stringify({fresh:extra,previous:old.length,totalHeights:heights.length,
    ...scan,...projectMerged(models,262144)}));
}
