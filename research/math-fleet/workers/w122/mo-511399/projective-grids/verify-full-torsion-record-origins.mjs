import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {R,add,sub,mul,sq,cmp} from './two-marked-family.mjs';
import {searchRationalOriginCharts} from './rational-origin-search.mjs';

const receipt=JSON.parse(readFileSync(new URL('./full-torsion-record-origin-receipt.json',import.meta.url),'utf8'));
const hash=value=>createHash('sha256').update(value).digest('hex');
const parse=value=>{
  const parts=value.replace(/\s+/g,'').split('/').map(BigInt);
  if(parts.length>2)throw Error('Invalid rational source coordinate');
  return R(parts[0],parts[1]??1n);
};
const format=([n,d])=>d===1n?String(n):n+'/'+d;
const plain=html=>html.replace(/<sup>(.*?)<\/sup>/gi,'^$1').replace(/<sub>(.*?)<\/sub>/gi,'_$1').replace(/<[^>]*>/g,'').replace(/&amp;/g,'&').trim();
const output=[];
for(const table of receipt.tables){
  let data;
  if(process.argv[2])data=readFileSync(join(process.argv[2],table.name));
  else {
    const response=await fetch('https://raw.githubusercontent.com/dujella/dujella.github.io/'+table.commit+'/tors/'+table.name);
    if(!response.ok)throw Error('Published source table unavailable');
    data=Buffer.from(await response.arrayBuffer());
  }
  if(hash(data)!==table.sourceSha256)throw Error('Immutable table checksum');
  const html=data.toString('utf8');let index=0;
  for(const match of html.matchAll(/<pre\b[^>]*>([\s\S]*?)<\/pre>/gi)){
    const block=plain(match[1]);
    if(!/Torsion points/i.test(block)||!/Independent points/i.test(block))continue;
    const expected=receipt.rows.find(row=>row.table===table.name&&row.index===index);
    if(!expected)throw Error('Unexpected source curve');
    const author=plain([...html.slice(0,match.index).matchAll(/<p\b[^>]*>([\s\S]*?)<\/p>/gi)].at(-1)[1]);
    if(author!==expected.author)throw Error('Curve attribution changed');
    const lhs=block.slice(0,block.indexOf('=')).replace(/\s+/g,'');
    if(!['y^2','y^2+xy','y^2+xy+y','y^2+y'].includes(lhs))throw Error('Unsupported source model');
    const a1=lhs.includes('xy')?1n:0n,a3=/\+y$/.test(lhs)?1n:0n;
    const identity=table.name==='z2z2.html'&&index===1;
    const torsion=block.split(/Torsion points\s*:/i)[1].split(/Independent points/i)[0];
    const roots=[...torsion.matchAll(/\[([^,\]]+),([^\]]+)\]/g)].map(m=>{
      const x=parse(m[1]),y=parse(m[2]);
      if(cmp(add(add(mul(R(2n),y),mul(R(a1),x)),R(a3)),R(0n)))throw Error('Torsion ordinate');
      const root=identity?x:mul(R(4n),x);
      if(root[1]!==1n)throw Error('Integral root expected');
      return String(root[0]);
    });
    if(roots.length!==3)throw Error('Three nonzero two-torsion points expected');
    const points=[...block.matchAll(/P_(\d+)\s*=\s*\[([^,\]]+),([^\]]+)\]/g)].map((m,i)=>{
      if(Number(m[1])!==i+1)throw Error('Generator enumeration');
      const x=parse(m[2]),y=parse(m[3]),X=identity?x:mul(R(4n),x);
      const Y=identity?y:add(add(mul(R(8n),y),mul(R(4n*a1),x)),R(4n*a3));
      const value=roots.reduce((p,r)=>mul(p,sub(X,parse(r))),R(1n));
      if(cmp(value,sq(Y)))throw Error('Generator square identity');
      return [format(X),format(Y)];
    });
    if(points.length!==expected.generators||hash(JSON.stringify([roots,points]))!==expected.normalizedPointsSha256)throw Error('Generator source digest');
    const result=searchRationalOriginCharts(roots,points,table.radius);
    for(const key of ['rationalCoordinates','positiveOrigins','eligibleCharts','maximumInputs','hits']){
      if(JSON.stringify(result[key])!==JSON.stringify(expected[key]))throw Error('Origin search differs at '+expected.index+' '+key);
    }
    output.push(expected);index++;
  }
  if(index!==receipt.rows.filter(row=>row.table===table.name).length)throw Error('Table coverage');
}
console.log(JSON.stringify({curves:output.length,coordinates:output.reduce((s,r)=>s+r.rationalCoordinates,0),
  verifiedGeneratorIdentities:output.reduce((s,r)=>s+r.generators,0),maximumInputs:Math.max(...output.map(r=>r.maximumInputs))}));
