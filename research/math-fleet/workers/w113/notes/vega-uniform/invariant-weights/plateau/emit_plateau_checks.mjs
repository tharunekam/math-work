import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';

function buildPlateauShards(){
  const files={},spans=[],t=(v,n)=>String(v).padStart(n,'0'),qualified=(p,q)=>'s'+t(p,2)+'_'+t(q,3);
  const options='\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\nnamespace VegaPlateauInteger.Checks\nopen VegaPlateauInteger\n\n';
  function join(names){if(names.length===1)return names[0];const m=names.length/2;return '(Span.join '+join(names.slice(0,m))+' '+join(names.slice(m))+')';}
  for(let p=0;p<13;p++){
    const groups=[];
    for(let k=0;k<8;k++){
      const mod='InvariantPlateauP'+t(p,2)+'G'+k,leaves=[];
      let body='import InvariantPlateauSpan\n'+options;
      for(let j=0;j<8;j++){
        const i=8*k+j,a=128*i,name=qualified(p,i);
        body+='theorem '+name+' : Span '+p+' '+a+' '+(a+128)+' :=\n  Span.segment '+a+' 128 rfl\n\n';
        leaves.push(name);spans.push([p,a,a+128]);
      }
      const first=1024*k,last=first+1024,n='group'+t(p,2)+'_'+k;
      body+='theorem '+n+' : Span '+p+' '+first+' '+last+' :=\n  '+join(leaves)+'\n\nend VegaPlateauInteger.Checks\n';
      files[mod+'.lean']=body;groups.push({mod,n});
    }
    files['InvariantPlateauPivot'+t(p,2)+'.lean']=groups.map(q=>'import '+q.mod).join('\n')+'\n'+options+
      'theorem pivot'+t(p,2)+' : Span '+p+' 0 8192 :=\n  '+join(groups.map(q=>q.n))+'\n\nend VegaPlateauInteger.Checks\n';
  }
  let body=Array.from({length:13},(_,i)=>'import InvariantPlateauPivot'+t(i,2)).join('\n')+'\n'+options+
    'theorem original_checked (p : Fin 13) (m : Fin 8192) : checked p.val m.val=true := by\n  fin_cases p\n';
  for(let p=0;p<13;p++)body+='  · exact Span.sound pivot'+t(p,2)+' m.val (Nat.zero_le _) m.isLt\n';
  files['InvariantPlateauOriginalChecks.lean']=body+'\nend VegaPlateauInteger.Checks\n#print axioms VegaPlateauInteger.Checks.original_checked\n';
  return {files,spans};
}

const read = name => readFileSync(new URL(name,import.meta.url),'utf8');
const sha = x => createHash('sha256').update(x).digest('hex');
const reg = JSON.parse(read('integer-shards.json'));
if (sha(read('InvariantPlateauInteger.lean')) !== reg.integer_source_sha256 ||
    sha(read('InvariantPlateauSpan.lean')) !== reg.span_source_sha256 ||
    sha(read('../../../c00-sharpness/C00PrimitiveGuard.lean')) !== reg.original_graph_sha256) throw Error('Original inputs');
const {files,spans} = buildPlateauShards();
if (Object.keys(files).length!==118 || spans.length!==reg.base_proofs) throw Error('Expected module count');
const base = Object.values(files).join('\n');
const physical = [...base.matchAll(/^theorem s(\d+)_(\d+) : Span (\d+) (\d+) (\d+) :=\n  Span.segment (\d+) 128 rfl$/gm)].map(m=>m.slice(1).map(Number));
if(physical.length!==832)throw Error('Missing base range');
for (let i=0;i<physical.length;i++){
  const [p,k,actual,a,b,ctor]=physical[i];
  if (p!==Math.floor(i/64) || k!==i%64 || actual!==p || a!==128*k || b!==a+128 || ctor!==a)throw Error('Physical coverage '+i);
}
for(const [filename,source] of Object.entries(files))if (sha(source)!==reg.generated[filename])throw Error(filename);
if(process.argv[2]){
  mkdirSync(process.argv[2],{recursive:true});
  for(const [filename,source] of Object.entries(files)) writeFileSync(join(process.argv[2],filename),source);
}
console.log(JSON.stringify({generated:Object.keys(files).length,literalRangeProofs:physical.length,indexPairs:13*8192,physicalPolicies:13*4096},null,2));
