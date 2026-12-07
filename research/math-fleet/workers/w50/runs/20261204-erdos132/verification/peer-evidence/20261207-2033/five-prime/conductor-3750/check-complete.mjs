import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const summary=JSON.parse(fs.readFileSync(path.join(dir,'complete.json'))),M=3750;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function near(i){if(i<=0||6*i>M)return false;const n=M/gcd(i,M);return [2,3,5].filter(p=>n%p===0).length>=2;}
const visited=new Set(),stars=[];for(let i=1;6*i<M;i++)for(let j=i+1;6*j<=M;j++)if(near(i)&&near(j)&&near(j-i)){
 const key=[i,j].join(','),reversed=[j-i,j].join(',');if(visited.has(reversed))continue;visited.add(key);stars.push([i,j]);
}
let count=0,nodes=0;const maxima={};for(const file of summary.files){const data=fs.readFileSync(path.join(dir,file.f)),id=createHash('sha1').update('blob '+data.length+String.fromCharCode(0)).update(data).digest('hex');if(id!==file.sha)throw Error(file.f+' hash');const b=JSON.parse(data);if(file.first!==count||b.records.length!==file.end-file.first||b.open||b.closed)throw Error(file.f+' range');let sub=0;for(const [i,j,n,h] of b.records){const s=stars[count++];if(i!==s[0]||j!==s[1]||n<1||h<4||h>6)throw Error('star or bound');sub+=n;maxima[h]=(maxima[h]||0)+1;}if(sub!==b.nodes||sub!==file.nodes)throw Error('nodes');nodes+=sub;}
if(count!==54392||count!==stars.length||nodes!==103722||maxima[4]!==16276||maxima[5]!==38113||maxima[6]!==3)throw Error('aggregate');
console.log(JSON.stringify({count,nodes,maxima,open:0,closed:0}));
