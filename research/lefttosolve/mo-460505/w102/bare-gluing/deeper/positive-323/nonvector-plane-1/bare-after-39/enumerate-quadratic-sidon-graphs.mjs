import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function quadraticSidonCatalogue(A,required,power=2) {
 if(power!==2&&power!==4)throw Error('Expected quadratic exponent 2 or 4');
 const add27=new Int8Array(729),mul27=new Int8Array(729),square=new Int8Array(27),frobenius=new Int8Array(27);
 const digits=n=>[n%3,Math.floor(n/3)%3,Math.floor(n/9)];
 const digit=Array.from({length:27},(_,n)=>digits(n));
 for(let x=0;x<27;x++)for(let y=0;y<27;y++){
  const a=digit[x],b=digit[y],p=[0,0,0,0,0];
  add27[27*x+y]=(a[0]+b[0])%3+3*((a[1]+b[1])%3)+9*((a[2]+b[2])%3);
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)p[i+j]+=a[i]*b[j];
  for(let k=4;k>=3;k--){p[k-2]+=p[k];p[k-3]+=p[k];}
  mul27[x*27+y]=p[0]%3+3*(p[1]%3)+9*(p[2]%3);
 }
 const fadd=(x,y)=>add27[x*27+y];
 for(let x=0;x<27;x++){square[x]=mul27[x*27+x];frobenius[x]=mul27[27*x+square[x]];}
 if(power===4)for(let x=0;x<27;x++){const y=square[x];square[x]=mul27[y*27+y];}
 if(Array.from({length:26},(_,i)=>i+1).some(x=>!Array.from({length:26},(_,j)=>mul27[27*x+j+1]).includes(1)))throw Error('Bad finite field');
 const vectors=[0],axes=[],digitsBy=new Int16Array(2187).fill(-1);digitsBy[0]=0;
 for(const x of required)if(digitsBy[x]<0){
  axes.push(x);const count=vectors.length;
  for(let c=1;c<=2;c++)for(let j=0;j<count;j++){
   const z=A.plus(vectors[j],c===1?x:A.neg[x]);if(digitsBy[z]>=0)throw Error('Repeated basis encoding');digitsBy[z]=vectors.length;vectors.push(z);
  }
 }
 if(axes.length!==6||!required.includes(0))throw Error('Expected an anchored six-flat');
 const dependent=required.filter(x=>x!==0&&!axes.includes(x)).map(x=>{let code=digitsBy[x];return axes.map(()=>{const a=code%3;code=Math.floor(code/3);return a;});});
 const n=axes.length,params=new Int8Array(n),used=new Uint8Array(27);used[0]=used[1]=1;params[0]=1;
 const pt=new Int16Array(729),image=new Int16Array(729),seen=new Int32Array(729),twice=new Int8Array(27);
 for(let x=0;x<27;x++)twice[x]=fadd(x,x);
 let trials=0,relations=0,independent=0,representatives=0,stamp=0;const ideals=new Map();
 function visit(depth){
  if(depth<n){for(let i=1;i<27;i++)if(!used[i]){params[depth]=i;used[i]=1;visit(depth+1);used[i]=0;}return;}
  trials++;
  for(const coeff of dependent){
   let u=0,v=0;for(let j=0;j<n;j++)if(coeff[j]){const x=params[j];u=fadd(u,coeff[j]===1?x:twice[x]);v=fadd(v,coeff[j]===1?square[x]:twice[square[x]]);}
   if(square[u]!==v)return;
  }
  relations++;
  for(let power=1;power<=2;power++)for(let i=1;i<n;i++){let q=params[i];for(let j=0;j<power;j++)q=frobenius[q];if(q<params[i])return;if(q>params[i])break;}
  representatives++;
  stamp++;pt[0]=0;image[0]=0;seen[0]=stamp;let size=1;
  for(let i=0;i<n;i++){
   for(let c=1;c<=2;c++){
    const u=c===1?params[i]:twice[params[i]],v=c===1?square[params[i]]:twice[square[params[i]]];
    for(let j=0;j<size;j++){
     const k=pt[j],t=fadd(k%27,u)+27*fadd(Math.floor(k/27),v);
     if(seen[t]===stamp)return;seen[t]=stamp;pt[c*size+j]=t;image[t]=vectors[c*size+j];
    }
   }
   size*=3;
  }
  independent++;const set=Array.from({length:27},(_,x)=>image[x+27*square[x]]).sort((a,b)=>a-b);
  if(required.some(x=>!set.includes(x)))throw Error('Graph failed to contain the anchors');
  const key=set.join(',');if(!ideals.has(key))ideals.set(key,{parameters:[...params],points:set,multiplicity:0});
  ideals.get(key).multiplicity++;
 }
 visit(1);return {field_polynomial:'x^3-x-1',required:[...required],basis:axes,dependencies:dependent,distinct_parameter_tuples:trials,passing_relations:relations,frobenius_representatives:representatives,independent_realizations:independent,graphs:[...ideals.values()]};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [file,power='2']=process.argv.slice(2);if(!file)throw Error('Expected OUTPUT');const e=literalSpecimen323();
 const required=[0,11,243,322,416,892,901,1781,2022];writeFileSync(file,JSON.stringify(quadraticSidonCatalogue(e.A,required,Number(power)))+'\n');
}
