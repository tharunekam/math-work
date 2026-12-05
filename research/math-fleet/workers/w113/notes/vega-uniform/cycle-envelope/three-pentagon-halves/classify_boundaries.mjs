import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {dirname,join} from 'node:path'
import {fileURLToPath} from 'node:url'

function classifyPentagonBoundaries(guard,core) {
 const R=Array.from({length:13},(_,i)=>i),bit=(m,i)=>m>>i&1,pop=m=>m?1+pop(m&(m-1)):0
 const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(x=>+x[1])
 const cycles=Array.from({length:8192},(_,i)=>i).filter(m=>pop(m)===5&&R.every(i=>!bit(m,i)||pop(m&rows[i])===2))
 const need=(p,msg)=>{if(!p)throw Error(msg)}
 need(cycles.length===66&&JSON.stringify(cycles)===JSON.stringify(core.cycles),'Original pentagons')
 const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0)
 const ax=x=>R.map(i=>R.reduce((s,j)=>s+bit(rows[i],j)*x[j],0))
 const uniform=core.integer_points.filter(x=>x.reduce((s,t)=>s+t,0)===13)
 need(uniform.length===76&&uniform.every(x=>dot(x,ax(x))===24),'Original uniform corner energy')
 const points=[],pts=new Map(),options=[]
 function pointId(x){const key=x.join(',');if(!pts.has(key)){pts.set(key,points.length);points.push(x)}return pts.get(key)}
 for(const m of cycles){
   const opt=[]
   for(const p of R)if(bit(m,p))for(let t=m;;t=(t-1)&m){
     if(!bit(t,p)&&pop(t)===2){
       const x=R.map(i=>i===p?1:2*bit(t,i))
       if(dot(x,ax(x))===4)opt.push(pointId(x))
     }
     if(t===0)break
   }
   need(opt.length===10&&new Set(opt).size===10,'Five-cycle half census')
   options.push(opt)
 }
 const products=points.map(x=>{const y=ax(x);return points.map(z=>dot(y,z))})
 const compare=(a,b)=>products[a][b]
 const quotient=new Map()
 function fiveClasses(support,first){
   if(quotient.has(support))return quotient.get(support)
   const ref=R.filter(i=>bit(first,i)), classes=R.map(()=>-1)
   for(const v of R)if(bit(support,v)){
     const i=ref.findIndex(j=>(rows[v]&support)===(rows[j]&support))
     if(i<0){quotient.set(support,null);return null}
     classes[v]=i
   }
   const groups=ref.map((_,i)=>R.reduce((s,v)=>s+(classes[v]===i?2**v:0),0))
   need(groups.every(m=>m!==0),'Empty quotient class')
   for(const u of R)for(const v of R)if(bit(support,u)&&bit(support,v)){
     need(bit(rows[u],v)===bit(rows[ref[classes[u]]],ref[classes[v]]),'Bad quotient graph')
   }
   quotient.set(support,groups);return groups
 }
 const pairs=[],triples=[],census={single:66,sharp_pairs:0,strict_pairs:0,sharp_triples:0,strict_triples:0,minimal_mixed_edge_counts:{},strict_triple_minimum_mixed_counts:{},sharp_pair_support_sizes:{},sharp_triple_support_sizes:{}}
 function add(h,k){h[k]=(h[k]||0)+1}
 for(let a=0;a<66;a++)for(let b=a+1;b<66;b++){
   const m=cycles[a]|cycles[b],groups=fiveClasses(m,cycles[a])
   let best=Infinity,code
   for(const [i,x] of options[a].entries())for(const [j,y] of options[b].entries())if(compare(x,y)<best){best=compare(x,y);code=i*10+j}
   add(census.minimal_mixed_edge_counts,best)
   if(groups){
     need(best===4&&[a,b].every(i=>groups.every(g=>pop(g&cycles[i])===1)),'Sharp edge quotient')
     pairs.push(-1);census.sharp_pairs++;add(census.sharp_pair_support_sizes,pop(m))
   }else{
     need(best<=1,'Strict edge certificate')
     pairs.push(code);census.strict_pairs++
   }
   for(let c=b+1;c<66;c++){
     const union=m|cycles[c],three=fiveClasses(union,cycles[a])
     if(three){
       need([a,b,c].every(i=>three.every(g=>pop(g&cycles[i])===1)),'Invalid quotient transversal')
       triples.push(-1);census.sharp_triples++;add(census.sharp_triple_support_sizes,pop(union));continue
     }
     let code3=-1,lowest=4
     search:for(const [i,x] of options[a].entries())for(const [j,y] of options[b].entries()){
       if(compare(x,y)>4)continue
       for(const [k,z] of options[c].entries()){
         const u=compare(x,y),v=compare(x,z),w=compare(y,z)
         if(v<=4&&w<=4&&Math.min(u,v,w)<4){code3=100*i+10*j+k;lowest=Math.min(u,v,w);break search}
       }
     }
     need(code3>=0,'No strict triple witness')
     triples.push(code3);census.strict_triples++;add(census.strict_triple_minimum_mixed_counts,lowest)
   }
 }
 const isSharp=Array.from(quotient.entries()).filter(([,v])=>v).sort((x,y)=>x[0]-y[0])
 need(census.strict_pairs===1817&&census.sharp_pairs===328&&census.strict_triples===45140&&census.sharp_triples===620,'Wrong boundary census')
 return {census,cycles,point_table:points,options,pair_codes:pairs,triple_codes:triples,quotient_classes:isSharp}
}

const here=dirname(fileURLToPath(import.meta.url))
const guard=readFileSync(process.argv[2],'utf8')
const sha=s=>createHash('sha256').update(s).digest('hex')
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('Wrong original graph source')
const core=readFileSync(join(here,'corners-and-bisections.json'),'utf8')
if(sha(core)!=='195a0d4bedf3ff92b361feccdabaaf385c7bdb5480f4023c6289d760ac3b7d08')throw Error('Wrong tetrahedral source')
const data=classifyPentagonBoundaries(guard,JSON.parse(core))
const expected=readFileSync(join(here,'boundary-certificate.json'),'utf8')
if(sha(expected)!=='babcf74a5e7818ab7ca5341e438e74438639ce96187685ee8db42c479cc6c54a'||JSON.stringify(data)+'\n'!==expected)throw Error('Boundary certificate differs')
process.stdout.write(JSON.stringify(data.census,null,2)+'\n')
