import fs from 'node:fs';
import crypto from 'node:crypto';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
function emitHardPackage(rows,rowsHash,targets){
 const codes=[];for(const [span,k] of [[2,0],[16,38642]])for(let d=1;d<=Math.floor(277/span);d++)for(let a=0;a<278-span*d;a++)codes.push(k+278*(d-1)+a);for(let j=43646;j<=43787;j++)codes.push(j);if(codes.length!==rows.length)throw Error('canonical rows');
 const db=rows.slice(),trace=[],summary=[],defs=[];let visits=0,leafCount=0,internal=0;
 function learn(c,h){const known=new Set(c.map(l=>-l));for(let i=0;i<h.length;i++){const r=db[h[i]-1];if(r.some(v=>known.has(v)))throw Error('satisfied hint');const a=r.filter(v=>!known.has(-v));if(i+1===h.length){if(a.length)throw Error('no final contradiction')}else{if(a.length!==1)throw Error('nonunit');known.add(a[0])}}
    const id=db.length+1;trace.push([id,...c,0,...h,0].join(' '));db.push(c);return id}
 function lit(g){return '['+g.map(v=>'('+String(Math.abs(v)-1)+','+(v>0?'true':'false')+')').join(', ')+']'}
 for(const t of targets){const g=t.final_guard,leaves=new Map(t.leaves.map(x=>[x.path.join(','),x.hints])),seen=new Set();const ownStart=trace.length;
  function build(node,path){const clause=[...g,...path].map(v=>-v);
   if(node===0){leafCount++;const k=path.join(',');seen.add(k);const hints=leaves.get(k),known=new Set([...g,...path]),words=[];
    for(let j=0;j<hints.length;j++){let n=hints[j];if(n<1||n>21602)throw Error('non-source hint');const row=rows[n-1];if(row.some(v=>known.has(v)))throw Error('already true');const free=row.filter(v=>!known.has(-v));let v=0;if(j+1===hints.length){if(free.length)throw Error('last true')}else{if(free.length!==1)throw Error('nonunit original');v=Math.abs(free[0])-1;known.add(free[0])}words.push(BigInt(codes[n-1]+v*65536));visits++}
    let tape=0n;for(const w of words.reverse())tape=tape*(1n<<25n)+w;return {id:learn(clause,hints),expr:'(.leaf '+hints.length+' '+tape.toString()+')'}}
   const [v,y,b]=node;if(path.some(l=>Math.abs(l)===v)||g.some(l=>Math.abs(l)===v))throw Error('repeated fork');const a=build(y,[...path,v]),z=build(b,[...path,-v]);internal++;return {id:learn(clause,[a.id,z.id]),expr:'(.split '+(v-1)+' '+a.expr+' '+z.expr+')'}}
  const proof=build(t.tree,[]);if(seen.size!==leaves.size)throw Error('unused leaves');const name='deepBlue'+t.case;defs.push('def '+name+'Guard : List Lit := '+lit(g)+'\n\nprivate def '+name+'Tree : Tree := '+proof.expr+'\n\ntheorem '+name+' : Excluded '+name+'Guard :=\n  exclude_tree _ '+name+'Tree (by decide +kernel)\n\n#print axioms '+name+'\n');summary.push({id:t.case,signed_guard:g,final_lrat_id:proof.id,steps:trace.length-ownStart,source_unit_leaves:leaves.size,original_hints:t.source_hints});
 }
 const namespace='Green17FastPropagation.F6.Hinted.DeepHardBlue',lean='import F6HintedRows\nnamespace '+namespace+'\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'+defs.join('\n')+'\nend '+namespace+'\n';const original='import F6OriginalModel\nimport F6DeepHardBlue\nnamespace Green17Bridge.FrontierSix\nopen '+namespace+'\n\n'+summary.map(z=>'theorem deepHardBlue'+z.id+' (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)\n    (hg : MatchesCube f deepBlue'+z.id+'Guard) : False :=\n  deepBlue'+z.id+' f (original_model f hs) hg\n\n#print axioms deepHardBlue'+z.id+'\n').join('\n')+'\nend Green17Bridge.FrontierSix\n';return {lean,original,lrat:trace.join('\n')+'\n',summary:{original_formula_sha256:rowsHash,cases:summary,source_row_visits:visits,original_rup_leaves:leafCount,source_dichotomies:internal,lrat_steps:trace.length}}
}
const dir=path.dirname(fileURLToPath(import.meta.url));
const raw=fs.readFileSync(process.argv[2]);
const sha=(b)=>crypto.createHash('sha256').update(b).digest('hex');
if(sha(raw)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729')throw Error('wrong formula digest');
const rows=raw.toString().split(/\r?\n/).filter(l=>l && !/^[cp]/.test(l)).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));
const out=emitHardPackage(rows,sha(raw),JSON.parse(fs.readFileSync(path.join(dir,'original-only-trees.json'))));
for(const [key,name] of [['lean','F6DeepHardBlue.lean'],['original','F6OriginalDeepHardBlue.lean'],['lrat','three-global-exclusions.lrat']]){
const found=fs.readFileSync(path.join(dir,name),'utf8');
if(found!==out[key]+"\n")throw Error('failed exact generated proof comparison '+name);
console.log(name,sha(found),Buffer.byteLength(found));
}
console.log(JSON.stringify(out.summary));
