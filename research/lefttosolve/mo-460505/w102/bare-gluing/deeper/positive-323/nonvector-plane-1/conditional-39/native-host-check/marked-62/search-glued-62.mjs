import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {nativeSupportScreen} from './native-support-screen.mjs';
import {prepare,supports} from './signed-native-marked-62.mjs';
import {walkNative,auditNativeTree} from './search-native-marked-62.mjs';
import {translatedFragmentScreen,combineNativeAndFragments} from './translated-fragment-screen.mjs';

export function fragments(){
  const p=new URL('../../../../short-domain/nonvector-fragments.json',import.meta.url);
  const data=inflateSync(Buffer.from(JSON.parse(readFileSync(p)).data,'base64'));
  if(createHash('sha256').update(data).digest('hex')!=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad')throw Error('Fragment integrity failure.');
  const fs=JSON.parse(data);
  if(fs.length!==3481)throw Error('Unexpected number of fragments.');
  return fs;
}
export function gluedTree(id,t,mid,n,prior) {
  const {E,allowed,banks}=prepare(id),glue=translatedFragmentScreen(fragments());
  const native=(rows,opts)=>combineNativeAndFragments(nativeSupportScreen(rows,opts),glue);
  return walkNative({E,allowed,banks,all:supports,native,id},t,mid,n,prior);
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [a,b,c,d,path,previous]=process.argv.slice(2),[id,t,mid,n]=[a,b,c,d].map(Number);
  if(![1379,1380,2748].includes(id)||![980,1977].includes(t)||!Number.isSafeInteger(n)||n<1||!path)throw Error('Expected TABLE D108 SUPPORT6_ID NODES OUTPUT [PRIOR].');
  const old=previous?JSON.parse(readFileSync(previous)):undefined;
  if(old) {
    if(old.mode!=='glued-native'||old.tree.table!==id||old.tree.d108!==t||old.tree.support6!==mid)throw Error('Wrong prior.');
    auditNativeTree(old.tree);
  }
  const tree=gluedTree(id,t,mid,n,old?.tree);auditNativeTree(tree);
  writeFileSync(path,JSON.stringify({mode:'glued-native',tree})+'\n');
  console.log(JSON.stringify({id,t,mid,status:tree.status,nodes:tree.records.length,pending:tree.pending.length}));
}
