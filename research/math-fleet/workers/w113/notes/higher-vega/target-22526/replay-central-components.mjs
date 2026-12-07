import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {physicalAdj,blocks,autos} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly,verifyPortfolio} from './replay-positive-cones.mjs';
import {auditPull,faceFacets} from './replay-price-faces.mjs';

const read = name => readFileSync(new URL(name,import.meta.url));
const json = name => JSON.parse(read(name));
const digest = data => createHash('sha256').update(data).digest('hex');

function rank(rows) {
  const prime=1000003, M=rows.map(r=>r.map(x=>((x%prime)+prime)%prime));
  let h=0;
  for(let col=0;col<12;col++){
    const j=M.findIndex((r,i)=> i>=h && r[col]!==0);
    if(j<0)continue;
    [M[h],M[j]]=[M[j],M[h]];
    let b=M[h][col], inv=1;
    for(let e=prime-2;e>0;e>>=1){if(e&1)inv=inv*b%prime;b=b*b%prime;}
    for(let k=h+1;k<M.length;k++){
      const m=M[k][col]*inv%prime;
      for(let j=col;j<12;j++)M[k][j]=((M[k][j]-(m*M[h][j])%prime)+prime)%prime;
    }
    h++;
  }
  return h;
}
export function replay(manifest) {
  const src=json('physical-regions.json'),domain=json('maximum-independent-price-forest.json'),p={sites:src.sites,vertices:src.rays};
  const adj=physicalAdj(),B=blocks(p,adj),by=[];
  for(const group of manifest.groups){
    const bytes=read(group.base);
    if(digest(bytes)!==group.sha256)throw Error('different starting proof spine');
    const roots=JSON.parse(bytes).cores;
    const root=roots.find(x=>x.I===group.I&&x.U===group.U);
    if(!root)throw Error('missing original price root');
    for(const sub of group.fragments){
      const b=sub.pieces?Buffer.concat(sub.pieces.map(piece=>{const a=read(piece.file);if(a.length!==piece.bytes||digest(a)!==piece.sha256)throw Error('invalid certificate fragment '+piece.file);return a;})):read(sub.file);
      if(digest(b)!==sub.sha256)throw Error('different certificate '+sub.file);
      let n=root;
      for(const i of sub.path) {
        if(n.pull===undefined||!n.children)throw Error('subpath outside original pulling tree');
        n=n.children.find(x=>x[0]===i)?.[1];
        if(!n)throw Error('missing path '+sub.path);
      }
      const hasPending=t=>Boolean(t.pending)||Boolean(t.children?.some(o=>hasPending(o[1])))||Boolean(t.left&&(hasPending(t.left)||hasPending(t.right)))||Boolean(t.positive&&(hasPending(t.positive)||hasPending(t.negative)));
      if(!hasPending(n))throw Error('already complete or overlapping frontiers');
      for(const k of Object.keys(n))delete n[k];
      const donor=JSON.parse(b);
      if(sub.packet){
        if(donor.mask!==manifest.mask || donor.I!==group.I || donor.U!==group.U ||
          !Array.isArray(donor.path) || donor.path.join('/')!==sub.path.join('/') ||
          !donor.tree || donor.summary?.open!==0) throw Error('unverified whole-region packet identity');
        Object.assign(n,donor.tree);
      }else Object.assign(n,donor);
    }
    by.push(auditPull({mask:22526,allow_pending:true,cores:[root]},p,domain,adj,B,autos,blocks,clipPoly,verifyPortfolio,faceFacets,rank));
  }
  return by;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const m=json(process.argv[2]||'central-components.json'),r=replay(m);
  if(m.expected && JSON.stringify(m.expected)!==JSON.stringify(r))throw Error('replay differs from registered results');
  console.log(JSON.stringify(r,null,2));
}
