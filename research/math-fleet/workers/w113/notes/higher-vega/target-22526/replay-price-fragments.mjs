import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {physicalAdj,blocks,autos} from '../capacity-price-cones/generate-price-forest.mjs';
import {auditPull,faceFacets} from './replay-price-faces.mjs';
import {clipPoly,verifyPortfolio} from './replay-positive-cones.mjs';
const byteHash=b=>createHash('sha256').update(b).digest('hex');
const read=n=>readFileSync(new URL(n,import.meta.url));
const json=n=>JSON.parse(read(n));
function rank(A){const q=1000003;const inv=x=>{let y=1,n=q-2;for(;n;n>>=1,x=x*x%q)if(n&1)y=y*x%q;return y};const a=A.map(z=>z.slice());let h=0;for(let i=0;i<12;i++){let j=h;for(;j<a.length&&!a[j][i];j++);if(j===a.length)continue;[a[h],a[j]]=[a[j],a[h]];const b=inv(a[h][i]);for(let j=h+1;j<a.length;j++){const f=a[j][i]*b%q;for(let k=i;k<12;k++)a[j][k]=(a[j][k]-f*a[h][k])%q;if(a[j][i])throw Error('elimination');}h++;}return h;}

export function restorePacket(index,readBytes=read){if(index.schema!=='physical-price-subtree-fragments-v1')throw Error('wrong manifest');const seen=new Set();function open(t){if(t.fragment){if(Object.keys(t).some(k=>!['fragment','sha256','bytes'].includes(k))||!/^[a-z0-9-]+\.json$/.test(t.fragment)||seen.has(t.fragment))throw Error('invalid fragment reference');seen.add(t.fragment);const bytes=readBytes(t.fragment);if(bytes.length!==t.bytes||byteHash(bytes)!==t.sha256)throw Error('fragment digest');return JSON.parse(bytes);}if(t.children)return {...t,children:t.children.map(([j,c])=>[j,open(c)])};return t;}const pkt={...index.packet,cores:index.packet.cores.map(open)};const raw=Buffer.from(JSON.stringify(pkt)+'\n');if(raw.length!==index.packet_bytes||byteHash(raw)!==index.packet_sha256)throw Error('whole packet digest');return pkt;}
if(process.argv[1]===fileURLToPath(import.meta.url)){const tag=process.argv[2]||'owner-1248';if(!/^[a-z0-9-]+$/.test(tag))throw Error('invalid packet tag');const pkt=restorePacket(json('price-fragments-'+tag+'.json')),r=json('physical-regions.json'),p={sites:r.sites,vertices:r.rays},adj=physicalAdj(),B=blocks(p,adj),forest=json('maximum-independent-price-forest.json'),result=auditPull(pkt,p,forest,adj,B,autos,blocks,clipPoly,verifyPortfolio,faceFacets,rank);if(JSON.stringify(result)!==JSON.stringify(json('price-fragments-'+tag+'-replay.json')))throw Error('replay differs');console.log(JSON.stringify(result,null,2));}
