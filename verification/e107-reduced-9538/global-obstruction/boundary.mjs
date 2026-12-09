import fs from 'node:fs'
import crypto from 'node:crypto'
import {execFileSync,spawnSync} from 'node:child_process'
import {encode16} from './formula.mjs'
const solver=process.argv[2], n=15
const original=fs.readFileSync(new URL('./formula.mjs',import.meta.url),'utf8')
if(original.split('const n=16,').length!==2)throw Error('expected generator shape')
const hex=x=>crypto.createHash('sha256').update(x).digest('hex')
const out={candidate_sha256:'aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222',solver_version:execFileSync(solver,['--version'],{encoding:'utf8'}).trim(),source_generator_sha256:hex(original),solver_sha256:hex(fs.readFileSync(solver)),results:[]}
function* tuples(k,start=0,labels=[]){if(!k){yield labels;return}for(let x=start;x<=n-k;x++)yield* tuples(k-1,x+1,[...labels,x])}
for(const anchor of [5,6]){
 const variant=original.replace('const n=16,','const n=15,').replace('put(O(6,7,8));put(O(6,7,9));put(-O(6,8,9));put(-O(7,8,9));',[
  [1,0,1,2],[1,0,1,3],[-1,0,2,3],[-1,1,2,3]].map(([s,...r])=>'put('+(s<0?'-':'')+'O('+r.map(i=>i+anchor).join(',')+'));').join(''))
 const {encode16:gen}=await import('data:text/javascript;base64,'+Buffer.from(variant).toString('base64'))
 const {vars,clauses,ids}=gen()
 const data='p cnf '+vars+' '+clauses.length+'\n'+clauses.map(c=>c.join(' ')+' 0').join('\n')+'\n'
 const name='boundary15-'+anchor
 fs.writeFileSync(name+'.cnf',data)
 const start=Date.now()
 const ans=spawnSync(solver,['-q','-t','70',name+'.cnf'],{encoding:'utf8',maxBuffer:300000,timeout:120000})
 fs.writeFileSync(name+'.log',(ans.stdout||'')+(ans.stderr||''))
 const result={labels:n,anchor,clauses:clauses.length,vars,source_sha256:hex(variant),cnf_sha256:hex(data),exit:ans.status,signal:ans.signal,seconds:(Date.now()-start)/1000}
 if(ans.status===10){
  const lits=ans.stdout.split('\n').filter(r=>r.startsWith('v ')).flatMap(r=>r.slice(2).trim().split(/\s+/).map(Number)).filter(Boolean)
  const sat=new Map(lits.map(l=>[Math.abs(l),l>0]))
  if(!clauses.every(c=>c.some(l=>sat.get(Math.abs(l))===(l>0))))throw Error('false witness')
  const sign=(a,b,c)=>sat.get(ids.get('o'+[a,b,c].join(',')))
  const signs=[...tuples(3)].map(t=>sign(...t)?'1':'0').join('')
  const P=(a,b,c,d)=>{const s=[sign(a,b,c),sign(a,b,d),sign(a,c,d),sign(b,c,d)];return s.slice(1).filter((v,i)=>v!==s[i]).length<=1}
  if(![...tuples(4)].every(t=>P(...t)))throw Error('packet')
  function chain(t,s){return t.slice(2).every((_,i)=>sign(t[i],t[i+1],t[i+2])===s)}
  const pos4=new Set,neg4=new Set,pos3=new Set,neg5=new Set
  for(const t of tuples(3))if(sign(...t))pos3.add(t[0]+','+t[2])
  for(const t of tuples(4))for(const s of [true,false])if(chain(t,s))(s?pos4:neg4).add(t[0]+','+t[3])
  for(const t of tuples(5)){if(chain(t,true))throw Error('noPos');if(chain(t,false))neg5.add(t[0]+','+t[4])}
  for(const t of tuples(6))if(chain(t,false))throw Error('noNeg')
  if([...pos4].some(e=>neg4.has(e))||[...pos3].some(e=>neg5.has(e)))throw Error('endpoint constraints')
  const a=anchor
  if(JSON.stringify([sign(a,a+1,a+2),sign(a,a+1,a+3),sign(a,a+2,a+3),sign(a+1,a+2,a+3)])!==JSON.stringify([true,true,false,false]))throw Error('central')
  Object.assign(result,{orientation_signs_in_lexicographic_triple_order:signs,orientation_sha256:hex(signs),orientations:signs.length,checked_all_original_cnf_clauses:true,checked_packet_noPos_noNeg_apart44_apart35_central_directly:true})
 }
 out.results.push(result)
 fs.writeFileSync('boundary15.json',JSON.stringify(out,null,2)+'\n')
 console.log(name,result.exit,result.seconds)
}
