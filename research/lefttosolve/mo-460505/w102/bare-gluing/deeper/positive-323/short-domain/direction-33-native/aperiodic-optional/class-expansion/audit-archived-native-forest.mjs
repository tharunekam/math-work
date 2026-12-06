import {readFileSync,existsSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

export async function auditArchivedRoot(primary,original,read){
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const valid=(value,message)=>{if(!value)throw Error(message+' at '+primary+'/'+original);};
  const plus=(x,y)=>{
    let n=0,place=1;
    for(let i=0;i<7;i++){n+=place*((x%3+y%3)%3);place*=3;x=Math.floor(x/3);y=Math.floor(y/3);}
    return n;
  };
  const minus=(x,y)=>plus(x,plus(y,y));
  const root=await read('root.json');
  if(!root)return {primary,original,status:'unavailable'};
  valid(root.primary===primary&&root.original_case===original&&root.native[0]===19,'Root identity');
  const stat={primary,original,native:root.native[1],nodes:0,terminal:{},coordinate_joins:0,missing:[],open_leaves:[]};
  const checkEmpty=(slots,counts)=>Array.isArray(slots)&&slots.length>0&&slots.every(s=>counts[s]===0);
  function checkDirect(local){
    valid(local&&typeof local==='object','Missing physical certificate');
    const proof=local.proof;if(!proof)return;
    for(const step of proof.trace||[]){
      const [x,y,d,t,z]=step;
      valid(Array.isArray(step)&&step.length===5&&[x,y,d,t,z].every(n=>Number.isInteger(n)&&0<=n&&n<2187),'Signed coordinates');
      valid(x!==y&&Math.min(minus(x,y),minus(y,x))===d&&minus(t,plus(x,y))===z,'Incorrect signed join');
      stat.coordinate_joins++;
    }
    if(proof.reason==='capacity')valid(new Set(proof.terminal).size>=28,'Capacity witness');
  }
  const r=root.receipt;
  if(r.status==='excluded_mandatory'){
    valid(checkEmpty(r.empty,r.remaining_counts),'Empty root domain');
    return {...stat,status:'excluded',root_status:r.status};
  }
  if(r.status==='excluded_direct'){checkDirect(r.physical);return {...stat,status:'excluded',root_status:r.status};}
  valid(r.status==='bounded'&&Array.isArray(r.smallest_options)&&r.smallest_options.length,'Unrecognized root');
  valid(eq(r.smallest_options,r.remaining_all_options[r.smallest_support]),'Initial branch domain');
  async function descend(prefix,s,ids){
    valid(ids.length===new Set(ids).size,'Repeated mandatory host ID');
    for(const id of ids){
      const path=[...prefix,[s,id]],name=path.map(pair=>pair.join('-')).join('_')+'.json';
      const rec=await read(name);
      if(!rec){stat.missing.push(path);continue;}
      valid(rec.primary===primary&&rec.original_case===original&&eq(rec.path,path),'Child identity');
      const c=rec.leaf;valid(eq(c.id,[s,id]),'Signed host identity');stat.nodes++;
      if(c.status==='bounded'){
        if(!c.next?.length){stat.open_leaves.push(path);continue;}
        await descend(path,c.next_support,c.next);continue;
      }
      if(c.status==='excluded_join') checkDirect(c.physical);
      else if(c.status==='excluded_intersection')valid(c.trace.status==='excluded'&&c.verified.terminal,'Physical translated intersection');
      else if(c.status==='excluded_domain')valid(checkEmpty(c.empty,c.counts),'Empty mandatory domain');
      else throw Error('Unrecognized signed-host terminal '+String(c.status));
      stat.terminal[c.status]=(stat.terminal[c.status]||0)+1;
    }
  }
  await descend([],r.smallest_support,r.smallest_options);
  return {...stat,status:stat.missing.length||stat.open_leaves.length?'unclassified':'excluded',root_status:r.status,
    mandatory_support:r.smallest_support,immediate_choices:r.smallest_options.length};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [label,...values]=process.argv.slice(2);if(!values.length||!['local','hosted'].includes(label))throw Error('Use local|hosted primary original [original ...].');
  const k=Number(values.shift());if(![1660,1664].includes(k)||(label==='hosted'&&k!==1660)||!values.length)throw Error('Invalid primary');
  for(const text of values){
    const i=Number(text);if(!Number.isSafeInteger(i)||i<0||i>300)throw Error('Invalid original case');
    const dir=(label==='hosted'?'../../hosted-native-1660-72/records/':'after-153/'+k+'-')+String(i).padStart(3,'0')+'/';
    const read=async name=>{const path=new URL(dir+name,import.meta.url);return existsSync(path)?JSON.parse(readFileSync(path)):null;};
    const r=await auditArchivedRoot(k,i,read);console.log(JSON.stringify(r));
  }
}
