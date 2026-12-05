import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {engine} from '../marked-62/partner-domains.mjs';
import {searchRoot,auditTree} from '../marked-62/search-marked-62.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');
const physicalHashes={
  1233:'559c1686345e9bcff6d122ed79d9eb43b8a656e0958b5b797aaa2acdba113adf',
  1528:'ecf8b9ed2e1e6df4ac3d5096d89902aa670f2c9686f67f9acf44540c4fe32518',
};
export function state(total,id) {
  if(!Object.hasOwn(physicalHashes,total))throw Error('Outside registered scope.');
  const root=read('../../signed-input-39.json'),arrows=read('../../conditional-39-implications.json');
  const previous=read('../../hosted/first-pass/sum-'+total+'.json');
  const bytes=inflateSync(Buffer.from(previous.physical_zlib_base64,'base64'));
  if(hash(bytes)!==physicalHashes[total]||previous.physical_sha256!==physicalHashes[total])throw Error('Physical hash differs.');
  const physical=JSON.parse(bytes);
  const source=read('../../../../global-vector-hosts/absolute-signed-635162.json');
  const mask=inflateSync(Buffer.from(source.bitmask_zlib_base64,'base64'));
  if(mask.length!==597872||hash(mask)!=='9ffb917eb0bcf1aff0ee780e3f70d4eb902c348fd32c468a21c00a896f6af4ad')throw Error('Signed mask differs.');
  const models=read('../../../../template-bank/joint-independent/global-cap/native-1334-seven.json');
  const model=models.groups.find(g=>g.signed_sum===total).rows.find(m=>m.signed_id===id);
  if(!model)throw Error('Unknown native model.');
  const E=engine(root,physical,arrows,model,mask,{periods:true,partition:true,exterior:true,exactTail:true,packing:true});
  const allowed=new Uint8Array(2187);
  for(const x of E.original)allowed[x]=1;
  return {E,allowed,model};
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const [a,b,c,path,prev]=process.argv.slice(2);
  const [total,id,budget]=[a,b,c].map(Number);
  if(!Number.isSafeInteger(budget)||budget<=0||!path)throw Error('Expected SIGNED_SUM NATIVE_ID NODES OUTPUT [PRIOR]');
  const {E,allowed}=state(total,id),prior=prev?JSON.parse(readFileSync(prev)):undefined;
  if(prior){if(prior.total!==total||prior.id!==id)throw Error('Checkpoint does not match.');auditTree(prior.tree,[]);}
  const tree=searchRoot(E,allowed,[],budget,prior?.tree);auditTree(tree,[]);
  writeFileSync(path,JSON.stringify({total,id,tree})+'\n');
  console.log(JSON.stringify({total,id,status:tree.status,nodes:tree.processed,pending:tree.pending.length}));
}
