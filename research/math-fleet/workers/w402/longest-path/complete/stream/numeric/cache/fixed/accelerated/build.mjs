import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';

function strip(src,comments=true){const s=src.split('\n').filter(x=>!x.startsWith('import ')&&!x.startsWith('#print axioms ')).join('\n');if(!comments)return s.trim();let out='',depth=0,str=false;for(let i=0;i<s.length;i++){const d=s.slice(i,i+2),c=s[i];if(depth){if(d==='/-'){depth++;i++;}else if(d==='-/'){depth--;i++;}else if(c==='\n')out+='\n';continue;}if(str){out+=c;if(c==='\\')out+=s[++i];else if(c==='"')str=false;continue;}if(d==='/-'){depth=1;i++;continue;}if(d==='--'){while(i<s.length&&s[i]!=='\n')i++;out+='\n';continue;}if(c==='"')str=true;out+=c;}if(depth||str)throw Error('unclosed lexical delimiter');return out.split('\n').map(x=>x.trimEnd()).join('\n').replace(/\n{3,}/g,'\n\n').trim();}

function rowDefinitions(src){
 const fragment=(first,after)=>{const a=src.indexOf(first),b=src.indexOf(after,a+first.length);if(a<0||b<0)throw Error('missing exact row definition');return src.slice(a,b).trim();};
 return 'namespace W402.EndpointMasks\n\n'+fragment('def removeLast ','theorem removeLast_hit')+'\n\n'+fragment('def sweepRows ','theorem sweepRows_hit')+'\n\nend W402.EndpointMasks';
}

export function accelerate(memo) {
  function once(s, before, after) {
    if(s.split(before).length!==2)throw Error('unique source substitution failed: '+before);
    return s.replace(before, after);
  }
  let s=memo.replaceAll('d.children order','d.fastChildren order');
  s=once(s,'previous.diagram.sparseEmbedding current.diagram (image previous current)',
    'previous.included current || previous.positiveEmbedding current (image previous current)');
  s=once(s,'    exact PackedBoard.covers G d placed order u fronts maximal (rules.floor _) short rules.cap\n      unmarked a b rules.exceptions rules.separated rules.near rules.independent rules.free',
    '    simpa only [PackedBoard.fastChildren_eq] using\n      PackedBoard.covers G d placed order u fronts maximal (rules.floor _) short rules.cap\n        unmarked a b rules.exceptions rules.separated rules.near rules.independent rules.free');
  s=once(s,'    exact Diagram.real_of_embedding (image old current)\n      (Diagram.embedding_of_sparse old.diagram current.diagram (image old current) hit) placed',
    '    rcases Bool.or_eq_true_iff.mp hit with included | mapped\n    · exact PackedBoard.real_included old current included placed\n    · exact Diagram.real_of_embedding (image old current)\n        (PackedBoard.embedding_of_positive old current (image old current) mapped) placed');
  return s;
}

function assemble(src, memo, last, incl, exact, fast){
 const base=strip(memo),index=src.indexOf(base);
 if(index<0||src.indexOf(base,index+1)!==-1)throw Error('expected one frozen memo module');
 const mods=[rowDefinitions(last),strip(incl),strip(exact),strip(fast),strip(accelerate(memo))];
 return src.slice(0,index)+mods.join('\n\n')+src.slice(index+base.length);
}

const here=fileURLToPath(new URL('.',import.meta.url));
const parent=fileURLToPath(new URL('..',import.meta.url));
const output=process.argv[2];
if(!output)throw Error('usage: node build.mjs OUTPUT_DIRECTORY');
mkdirSync(output,{recursive:true});
execFileSync(process.execPath,[join(parent,'assemble.mjs'),output],{stdio:'inherit'});
const text=p=>readFileSync(p,'utf8');
const candidate=assemble(text(join(parent,'candidate.lean')),text(join(parent,'FixedPathMemo.lean')),
  text(join(parent,'pruning/LastNeighbors.lean')),text(join(parent,'inclusions/PackedInclusion.lean')),
  text(join(here,'RowEquality.lean')),text(join(here,'FastChildren.lean')));
const raw=Buffer.from(candidate),hash=createHash('sha256').update(raw).digest('hex');
const want=JSON.parse(text(join(here,'source.json')));
if(raw.length!==want.bytes||hash!==want.sha256||!raw.equals(readFileSync(join(here,'candidate.lean'))))throw Error('source reconstruction differs');
writeFileSync(join(output,'Accelerated.lean'),raw);
console.log(JSON.stringify({bytes:raw.length,sha256:hash}));
