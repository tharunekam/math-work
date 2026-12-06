import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { root, parameters, exactData, moduli } from './pronic-family-search.mjs';
function orderedFamily(power){
  const limit=10n**BigInt(power),maxJ=2*power+1,rows=[],stats={nBound:2*maxJ+2,jBound:maxJ,tried:0,maxN:0,maxJ:0};
  for(let n=1;n<=stats.nBound;n++){
    const t=n*(n+1),a=t-1;
    for(const sign of [-1,1])for(const residue of parameters(n,sign)){
      const first=residue||a;
      for(let j=first;j<=maxJ;j+=a){
        const numerator=4*j*j+(4+2*sign)*j+sign;
        if(numerator%a!==0)throw Error('Inverse regularity');
        if((j-1)*2*((2*t-1).toString(2).length-1)>limit.toString(2).length+1)break;
        const z=exactData(t,j,sign);stats.tried++;
        if(z.c>limit)break;
        stats.maxN=Math.max(stats.maxN,n);stats.maxJ=Math.max(stats.maxJ,j);
        rows.push({n,t,sign,j,c:String(z.c),known:z.known.map(String)});
      }
    }
  }
  return {power,stats,rows};
}

function bitBand(row,height,first=2){
  
  const {n,t,j,sign}=row,a=t-1,b=4*t,c=BigInt(row.c);
  const tables=[];
  for(const m of moduli){
    const A=a%m,B=b%m,C=Number(c%BigInt(m));
    const sq=new Uint8Array(m),good=new Uint8Array(m);
    for(let i=0;i<m;i++)sq[i*i%m]=1;
    let num=0;
    for(let x=0;x<m;x++){good[x]=sq[((1+A*x)%m)*((1+B*x)%m)%m*((1+C*x)%m)%m];num+=good[x];}
    if(num===m)continue;
    const mask=new Int32Array(m);
    for(let w=0;w<m;w++){
      let z=0;for(let k=0;k<32;k++)if(good[(32*w+k)%m])z|=1<<k;
      mask[w]=z;
    }
    tables.push({m,mask,ratio:num/m});
  }
  tables.sort((l,r)=>l.ratio-r.ratio);
  const marks=[],extras=[],known=new Set(row.known),A=BigInt(a),B=BigInt(b);let residual=0,lookups=0;
  const lastWord=Math.floor(height/32),firstWord=Math.floor(first/32);
  for(let w=firstWord;w<=lastWord;w++){
    let bits=-1;
    for(let u=0;u<tables.length&&bits;u++){const tab=tables[u];bits&=tab.mask[w%tab.m];lookups++;}
    while(bits){const bit=bits&-bits,x=32*w+31-Math.clz32(bit);bits^=bit;
      if(x<first||x>height)continue;residual++;
      const X=BigInt(x),F=(1n+A*X)*(1n+B*X)*(1n+c*X);
      if(root(F)**2n!==F)continue;
      marks.push(x);if(!known.has(String(x)))extras.push(x);
    }
  }
  return {n,t,j,sign,residual,lookups,marks,extras};
}
const expected=JSON.parse(readFileSync(new URL('./pronic-coefficient-order.json',import.meta.url),'utf8'));
const {power,height}=expected,{rows}=orderedFamily(power);
const actual={power,height,models:rows.length,maxN:0,maxJ:0,tests:0,wordLookups:0,residual:0,positive:[]};
for(const row of rows){
  const {n,sign,j,marks,extras,lookups,residual}=bitBand(row,height);
  actual.maxN=Math.max(actual.maxN,n);
  actual.maxJ=Math.max(actual.maxJ,j);
  actual.tests+=height-1;
  actual.wordLookups+=lookups;
  actual.residual+=residual;
  if(marks.length)actual.positive.push({n,sign,j,marks,extras});
}
assert.deepEqual(actual,expected);
console.log(JSON.stringify(actual,null,2));