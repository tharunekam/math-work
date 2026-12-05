import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
export function auditQuadraticCatalogue(physicalAnchors) {
 const encode=d=>d.reduceRight((v,a)=>v*3+a,0),digits=(n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/3**i)%3);
 const xs=Array.from({length:27},(_,i)=>digits(i,3)),plus=new Uint8Array(27*27),neg=new Uint8Array(27);
 for(let i=0;i<27;i++){neg[i]=encode(xs[i].map(a=>(3-a)%3));for(let j=0;j<27;j++)plus[27*i+j]=encode(xs[i].map((a,k)=>(a+xs[j][k])%3));}
 const add=(x,y)=>plus[x*27+y],sub=(x,y)=>add(x,neg[y]);
 function poly(x,y){const c=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=xs[x][i]*xs[y][j];
  for(let j=4;j>=3;j--){c[j-2]+=c[j];c[j-3]+=2*c[j];}return encode(c.slice(0,3).map(a=>a%3));}
 let logarithms=new Int8Array(27).fill(-1),powers=[];
 for(let g=2;g<27;g++){logarithms.fill(-1);powers=[];let x=1;while(logarithms[x]<0){logarithms[x]=powers.length;powers.push(x);x=poly(x,g);}if(powers.length===26)break;}
 if(powers.length!==26)throw Error('Bad cyclic group');
 const mul=(x,y)=>x&&y?powers[(logarithms[x]+logarithms[y])%26]:0,sq=x=>mul(x,x);
 function compatible(a,b,c,d){const u=add(c,d);return mul(sub(a,u),sub(b,u))===mul(c,d);}
 const basis=[11,243,322,416,892,901],graphs=new Set();let normalized=0,fullRank=0;
 function restore(param){
  const m=param.map((x,i)=>[...digits(x,3),...digits(sq(x),3),...digits(basis[i],7)]);
  for(let j=0;j<6;j++){
   let pivot=j;while(pivot<6&&m[pivot][j]===0)pivot++;if(pivot===6)return null;
   [m[pivot],m[j]]=[m[j],m[pivot]];const f=m[j][j];m[j]=m[j].map(v=>v*f%3);
   for(let i=0;i<6;i++)if(i!==j){const v=m[i][j];for(let k=j;k<13;k++)m[i][k]=(m[i][k]+6-v*m[j][k])%3;}
  }
  return Array.from({length:27},(_,x)=>{const row=[...digits(x,3),...digits(sq(x),3)],image=new Uint8Array(7);for(let j=0;j<6;j++)for(let k=0;k<7;k++)image[k]=(image[k]+row[j]*m[j][6+k])%3;return encode([...image]);}).sort((a,b)=>a-b);
 }
 for(let a=2;a<27;a++)for(let b=2;b<27;b++)if(a!==b){
  const second=[];for(let c=2;c<27;c++)if(c!==a&&c!==b)for(let d=2;d<27;d++)if(c!==d&&d!==a&&d!==b&&compatible(a,b,c,d))second.push([c,d]);
  for(let f=2;f<27;f++)if(f!==a&&f!==b&&compatible(a,b,1,f))for(const [c,d] of second)if(f!==c&&f!==d){
   normalized++;const g=restore([1,c,a,b,f,d]);if(!g)continue;fullRank++;
   if(g.length!==27||new Set(g).size!==27||!physicalAnchors.every(x=>g.includes(x)))throw Error('Incorrect reconstructed graph');
   graphs.add(g.join(','));
  }
 }
 return {normalized,fullRank,distinct:graphs.size,graphs:[...graphs].sort()};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [input,out]=process.argv.slice(2);if(!out)throw Error('Expected CATALOGUE OUTPUT');const c=JSON.parse(readFileSync(input)),r=auditQuadraticCatalogue(c.required),external=c.graphs.map(g=>g.points.join(',')).sort();if(JSON.stringify(external)!==JSON.stringify(r.graphs))throw Error('Disagreeing complete graph sets');const sha256=createHash('sha256').update(JSON.stringify(r.graphs)).digest('hex');writeFileSync(out,JSON.stringify({field_polynomial:'x^3-x+1',factored_equation:'(a-c-d)(b-c-d)=cd',normalized:r.normalized,fullRank:r.fullRank,distinct:r.distinct,canonical_graphs_sha256:sha256})+'\n');}
