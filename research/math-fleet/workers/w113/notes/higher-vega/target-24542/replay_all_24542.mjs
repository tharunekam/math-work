import {readFileSync,existsSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {physicalAdj,autos,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {verifyHardPricePacket as verifyFirst} from './verify_price_cones.mjs';
import {verifyHardPricePacket as verifySecond} from './verify_pulled_price_cones.mjs';
import {verifyHardPricePacket as verifyCheckpoint} from './verify_price_checkpoint.mjs';

export function coverage(seed,adj,packets) {
  const {residuals,stats}=verifySeedForest(seed,adj),sites=seed.sites,n=sites.length,unit=2**n;
  const maps=autos({sites},adj),keys=new Set(),physical=new Set(),expected=new Set();
  const expand=(code,dst)=>{const i=Math.floor(code/unit),u=code%unit;
    for(const perm of maps){const map=m=>perm.reduce((a,j,k)=>a|(((m>>k)&1)<<j),0);dst.add(unit*map(i)+map(u));}};
  for(const [i,r] of residuals.entries()){
    const code=r.I*unit+r.U;if(seed.orbits[i]!==code)throw Error('representative order mismatch');
    expand(code,expected);
  }
  if(expected.size!==stats.exact_open)throw Error('physical orbit enumeration mismatch');
  const counts={leaves:0,controls:0,terms:0};
  for(const {roots,receipt} of packets){
    const add=new Set();
    for(const r of roots){const code=unit*r.I+r.U;
      if(!seed.orbits.includes(code)||keys.has(code)||(r.index!==undefined&&seed.orbits[r.index]!==code))throw Error('wrong or duplicate root');
      keys.add(code);expand(code,add);}
    if(add.size!==receipt.physicalCones||roots.length!==receipt.representatives||receipt.pending)throw Error('coverage and receipt disagree');
    for(const a of add){if(physical.has(a)||!expected.has(a))throw Error('bad physical cone');physical.add(a);}
    for(const k of Object.keys(counts))counts[k]+=receipt[k];
  }
  const ownerInfo=seed.forest.map(({I})=>{const owned=a=>[...a].filter(x=>Math.floor(x/unit)===I).length;
    return {I,sites:sites.filter((_,k)=>I>>k&1),covered:owned(physical),total:owned(expected)};});
  return {representatives:keys.size,totalRepresentatives:seed.orbits.length,physical:physical.size,totalPhysical:expected.size,
    missing:seed.orbits.flatMap((v,i)=>keys.has(v)?[]:[i]),counts,ownerInfo};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
  const seed=read('../capacity-price-cones/24542-price-forest.json'),adj=physicalAdj(),poly=weightPoly(adj,24542),packets=[];
  const check=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('saved replay mismatch');};
  for(const [key,verify] of [['first',verifyFirst],['second',verifySecond]]){
    const packet=read('price-cones-'+key+'.json'),receipt=verify(packet,poly,seed,adj);
    check(receipt,read('price-cones-'+key+'-replay.json'));packets.push({roots:packet.cores,receipt});
  }
  for(let i=0;i<seed.orbits.length;i++){
    const name='checkpoints/root-'+i+'.json';if(!existsSync(new URL(name,import.meta.url)))continue;
    const stored=read('checkpoints/receipt-'+i+'.json'),tree=read(name);
    if(tree.index!==i)throw Error('wrong checkpoint filename');
    const receipt=verifyCheckpoint({mask:24542,allowPending:!!stored.pending,cores:[tree]},poly,seed,adj);
    check(receipt,stored);if(!receipt.pending)packets.push({roots:[tree],receipt});
  }
  const result=coverage(seed,adj,packets);if(process.argv.includes('--require-complete')&&result.missing.length)throw Error('incomplete coverage');
  console.log(JSON.stringify(result,null,2));
}
