import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
const hash = x => createHash('sha256').update(x).digest('hex');
const read = p => fs.readFileSync(fileURLToPath(new URL(p,import.meta.url)),'utf8');
function indexDeclarations(source){
 let depth=0,str=false,lines=source.split('\n'),lex=[];for(let line of lines){let clean='';for(let i=0;i<line.length;i++){let x=line[i],y=line.slice(i,i+2);if(depth>0){if(y==='/-'){depth++;i++;}else if(y==='-/'){depth--;i++;}clean+=' ';continue;}if(str){if(x==='\\')i++;else if(x==='"')str=false;clean+=' ';continue;}if(y==='--')break;if(y==='/-'){depth++;i++;clean+=' ';continue;}if(x==='"'){str=true;clean+=' ';continue;}clean+=x;}lex.push(clean);}
 const decl=/^(?:(?:private|protected|noncomputable|partial)\s+)*(def|theorem|abbrev|inductive|structure|instance|class)\s+([^\s(:{[]+)/,cmd=/^(?:namespace|end|open|variable|universe|section|attribute|set_option|mutual|infix|notation|macro|export|local)\b/;const blocks=[],scopes=[];let current=null;const close=i=>{if(current){current.end=i;current.code=lex.slice(current.start,i).join('\n');blocks.push(current);current=null;}};for(let i=0;i<lex.length;i++){let l=lex[i],m=l.match(decl);if(m){close(i);current={kind:m[1],full:(scopes.length?scopes.join('.')+'.':'')+m[2],base:m[2].split('.').at(-1),start:i};}else if(cmd.test(l)){close(i);if(l.startsWith('namespace '))scopes.push(l.split(/\s+/)[1]);else if(/^end\b/.test(l))scopes.pop();}}close(lines.length);return {lines,lex,blocks};
}
function extract(source,indexDeclarations){
  const names={
    'W402.GrowthProgram':'Board adjacent addEdge required count matrixRow initialLabels initialMask namedRowBits prunedLabels pastRows guardNamed guardedChildren marksReady allSetBits sparseEdges imageBits sparseEither',
    'W402.EndpointMasks':'unionMasks eraseTarget withoutBits scanRow pruneRows pruneRowCycles',
    'W402.EndpointCapacity':'flagCount visibleDegree highOrMarked saturatedAt',
    'W402.GrowthProgram.NeighborBundles':'bundles addNamed addFresh',
    'W402.RowClasses':'cluster rowKey groups',
    'W402.MemoProof':'Cache State Action Program Program.seal forest Program.visit Program.check',
    'W402.MemoProof.Cache':'left right value? get put',
    'W402.PackedMemo':'byte varint factorial unrank permutation image',
    'W402.ConcreteMemo':'highPair',
    'W402.BlockMemo':'Advice action Reader program',
    'W402.BlockData':'Bytes field headerAt start shape cursor nodes length addBits shapeBits root retained read stableTest test scan',
    'W402.BlockNumbers':'instructions units roots retained current'
  };
  const remaining=new Set(Object.entries(names).flatMap(([ns,items])=>items.split(' ').map(i=>ns+'.'+i))),seen=[], core=[],data=[];
  const {lines,blocks}=indexDeclarations(source);const byLine=new Map(blocks.map(b=>[b.start,b]));const spaces=[];
  for(let i=0;i<lines.length;i++){
    const line=lines[i];
    if(/^namespace /.test(line)){spaces.push({name:line.split(/\s+/)[1],opens:[]});continue;}
    if(/^end\b/.test(line)){spaces.pop();continue;}
    if(line.startsWith('open ')){spaces.at(-1)?.opens.push(line);continue;}
    const b=byLine.get(i);if(!b||!remaining.delete(b.full))continue;
    const ns=spaces.map(x=>x.name).join('.');
    let os=spaces.flatMap(f=>f.opens).map(l=>l.replace(/^open SimpleGraph\s*/,'open ').replace(/ \(Stable highPair\)$/,' (highPair)').trim()).filter(l=>l!=='open');
    const raw=lines.slice(b.start,b.end).join('\n').trimEnd(), target=ns==='W402.BlockNumbers'?data:core;
    target.push({ns,os,raw});seen.push({name:b.full,text:raw});
  }
  if(remaining.size)throw Error('missing '+[...remaining]);
  function render(coll){let out=[],cur='',op='';for(const {ns,os,raw} of coll){let next=os.join('\n');if(cur!==ns||op!==next){if(cur)out.push('end '+cur);cur=ns;op=next;out.push('namespace '+ns+(op?'\n'+op:''));}out.push(raw);}if(cur)out.push('end '+cur);return out.join('\n\n')+'\n';}
  return {core:'import Init\n\n'+render(core),data:'import BlockCore\n\n'+render(data),declarations:seen};
}
const source=read('../candidate.lean'), manifest=JSON.parse(read('./source-map.json'));
if(hash(source)!==manifest.source_sha256)throw Error('candidate digest');
const {core,data,declarations}=extract(source,indexDeclarations);
if(core!==read('./BlockCore.lean')||data!==read('./BlockConstants.lean'))throw Error('computation declaration mismatch');
if(JSON.stringify(declarations.map(x=>[x.name,hash(x.text)]))!==JSON.stringify(manifest.declarations))throw Error('declaration digest mismatch');
const idx=indexDeclarations(source);
for(const point of manifest.intervals){const full='W402.BlockNumbers.'+point.declaration;const b=idx.blocks.find(x=>x.full===full);if(!b||hash(idx.lines.slice(b.start,b.end).join('\n').trimEnd())!==point.sha256)throw Error(full);}
console.log('Verified',declarations.length,'original computation declarations and',manifest.intervals.length,'original interval proofs.');

const path = process.argv[2];
if (path) {
  fs.mkdirSync(path, {recursive:true});
  const options='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n';
  for (const [index,point] of manifest.intervals.entries()) {
    const name='W402.BlockNumbers.'+point.declaration;
    const b=idx.blocks.find(x=>x.full===name);
    const statement=idx.lines.slice(b.start,b.end).join('\n').trimEnd().replace('private theorem '+point.declaration, 'theorem '+point.declaration);
    const source='import BlockCoverage\n\nnamespace W402.BlockNumbers\nopen W402.BlockData\n\n'+options+statement+'\n\n#print axioms '+point.declaration+'\n\nend W402.BlockNumbers\n';
    const nameOut='Interval'+String(index).padStart(3,'0')+'.lean';
    fs.writeFileSync(path+'/'+nameOut,source);
  }
}
