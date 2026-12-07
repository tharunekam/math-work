/* Physical and signed replay for the original D33 native frontier. Each invocation
 * screens one already validated prefix on its specified compulsory native mark. */
export const screenNext = (kit,world,root)=>{
 const {G,flags,negative,assert,inputs,enumerate,ops,direct}=kit,{N,F,rep,opp,sub,add,D}=G;
 const keys=[root.keys[0],root.keys[2],root.keys[1],...root.keys.slice(3)],signs=keys.map(k=>G.bank.get(k)),mark=root.required_support;
 const group=enumerate(inputs,G,{keys},mark);
 if(root.planned_upper_ids)assert.ok(group.survivors.every(k=>root.planned_upper_ids.includes(Number(k.split(':')[1]))));
 const directFailures=[],left=[],planes=[];
 for(const key of group.survivors){
  const hosts=[...signs,G.bank.get(key)],r=direct(G,flags,hosts);
  if(r.status==='excluded'){directFailures.push({k:key,proof:r,n:ops.auditDirect(G,flags,hosts,r)});continue}
  left.push(key);
  const local=ops.localLineFlags(G,flags,hosts,r.strengthened);
  const pos=Array.from({length:F},()=>[]);
  for(let i=0;i<local.flags.length;i++)if(local.flags[i]===1)pos[Math.floor(i/N)].push(i%N);
  const table=D.slice();
  for(const host of hosts.slice(2))for(const [d,t]of host){assert.ok(table[d]<0||table[d]===t);table[d]=table[opp[d]]=t}
  const env={G,bare:local.flags,positives:pos,primary:hosts[0],secondary:hosts[1],baseDefects:table,p1Outside:new Set(),negative};
  const proof=ops.solveMarkedIntersection(env,0,0),checked=proof.status==='excluded'?ops.verifyMarkedLeaf(env,proof):null;
  planes.push({world,keys:[...root.keys,key],physical_sha256:G.codec.sha256(local.flags),proof,checked});
 }
 return {world,original_signed_hosts:root.keys,required_support:mark,universe:group.domain,raw_rejections:group.rejected,signed_options:group.survivors.map(k=>Number(k.split(':')[1])),direct:directFailures,after_direct:left,signed_intersections:planes,after_intersections:planes.filter(p=>!p.checked).map(p=>p.keys.at(-1))};
};
export const packGroups = (groups,world)=>{const proof_dictionary=[],ord=new Map();return{specimen:323,assumption:[1297,33],world,native_id:groups[0].original_signed_hosts[2],plan:'6c3744fca689f1eebfccc37dda8b40ef3cf14186',groups:groups.map(({raw_rejections,...g})=>({...g,rejections:raw_rejections.map(([k,p])=>{const str=JSON.stringify(p);if(!ord.has(str)){ord.set(str,proof_dictionary.length);proof_dictionary.push(p)}return[Number(k.split(':')[1]),ord.get(str)]})})),proof_dictionary}};
