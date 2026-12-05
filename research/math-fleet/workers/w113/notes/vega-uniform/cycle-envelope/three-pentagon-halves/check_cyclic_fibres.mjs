import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
const guard=readFileSync(process.argv[2],'utf8'), raw=readFileSync(process.argv[3],'utf8')
const digest=(s)=>createHash('sha256').update(s).digest('hex')
if(digest(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('Wrong original graph')
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(x=>+x[1])
const R=Array.from({length:13},(_,i)=>i),bit=(m,i)=>m>>i&1,pop=m=>m?1+pop(m&(m-1)):0,sub=(a,b)=>(a&b)===a
const masks=Array.from({length:8192},(_,i)=>i)
const cycles=masks.filter(m=>pop(m)===5&&R.every(i=>!bit(m,i)||pop(m&rows[i])===2))
const cert=[]
for(const support of masks){
 const inside=cycles.filter(c=>sub(c,support));if(!inside.length)continue
 const active=R.filter(i=>bit(support,i))
 if(new Set(active.map(i=>rows[i]&support)).size!==5)continue
 const vertices=R.filter(i=>bit(inside[0],i)),start=vertices[0]
 const representatives=[start,vertices.find(i=>bit(rows[start],i))]
 while(representatives.length<5){
   const next=vertices.find(i=>bit(rows[representatives.at(-1)],i)&&!representatives.includes(i))
   if(next===undefined)throw Error('Cycle order');representatives.push(next)
 }
 const fibres=R.map(v=>bit(support,v)?representatives.findIndex(i=>(rows[i]&support)===(rows[v]&support)):0)
 if(fibres.some(n=>n<0||n>4))throw Error('Missing class')
 for(const i of active)for(const j of active){
   if(Boolean(bit(rows[i],j))!==[1,4].includes((fibres[i]-fibres[j]+5)%5))throw Error('False quotient')
 }
 const classes=representatives.map((_,c)=>active.reduce((s,i)=>s+(fibres[i]===c?2**i:0),0))
 if(classes.reduce((s,x)=>s*pop(x),1)!==inside.length||inside.some(m=>classes.some(g=>pop(m&g)!==1)))throw Error('Transversal census')
 cert.push({support,representatives,classes,fiber_on_original_vertices:fibres,contained_cycles:inside})
}
const maximal=cert.filter(x=>!cert.some(y=>x.support!==y.support&&sub(x.support,y.support))).map(x=>x.support)
if(cert.length!==324||maximal.length!==42||JSON.stringify({cert,maximal})+'\n'!==raw)throw Error('Original fiber registry differs')
process.stdout.write(JSON.stringify({supports:cert.length,maximal:maximal.length,sha256:digest(raw)},null,2)+'\n')
