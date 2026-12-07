/* Complete and locally searchable record of the cited snapshot. Node >=18. */
const fs = require('node:fs')
const path = require('node:path')
const crypto = require('node:crypto')
const base = __dirname
function sha(buf) {
  return crypto.createHash('sha1').update('blob ' + buf.length + '\0').update(buf).digest('hex')
}
function extract(s) {
  const lines = s.split('\n'), ranges = []
  const heads = []
  const proof = /^\s*(?:#{1,6}\s+|\*{0,2})?(?:proof(?:\s+of\b|[\s.}:*]|$)|demonstration\b)/i
  const claim = /^(?:#{1,6}\s+.*?\b(?:theorem|proposition|lemma|corollar(?:y|ies)|statement|results?|consequences?|conclusion|scope|limitation|obstruction|counterexample|necessary condition|unresolved|open question)\b|(?:\*{1,2}|_{1,2})?(?:main\s+)?(?:theorem|proposition|lemma|corollary|claim)\b)/i
  function add(start,end) {
    while(start<end && !lines[start].trim()) start++
    while(end>start && !lines[end-1].trim()) end--
    if(start<end) ranges.push([start+1,end])
  }
  for(let k=0;k<lines.length;k++) {
    const m=lines[k].match(/^(#{1,6})\s+(.+)/)
    if(m) heads.push([k+1,m[1].length,m[2]])
  }
  const title=heads.find(x=>x[1]===1)?.[2]||lines.find(x=>x.trim())||''
  let end=Math.min(lines.length,48)
  for(let j=2;j<end;j++) if(proof.test(lines[j])){end=j;break}
  add(0,end)
  for(let i=0;i<lines.length;i++) if(claim.test(lines[i])) {
    let end=Math.min(i+31,lines.length)
    for(let j=i+1;j<end;j++) if(proof.test(lines[j]) || /^#{1,6}\s/.test(lines[j])){end=j;break}
    add(i,end)
  }
  for(const h of heads.filter(x=>/\b(limitations?|scope|open|unresolved|verdict)\b/i.test(x[2]))) add(h[0]-1,Math.min(lines.length,h[0]+14))
  ranges.sort((x,y)=>x[0]-y[0]);const merged=[]
  for(const [lo,hi] of ranges) {const r=merged.at(-1);if(r&&r[1]+1>=lo)r[1]=Math.max(r[1],hi);else merged.push([lo,hi])}
  return {title,headings:heads,passages:merged.map(([first,last])=>({first,last,text:lines.slice(first-1,last).join('\n')}))}
}
function loadAll() {
  const head=fs.readFileSync(path.join(base,'all-paths.tsv'),'utf8').trimEnd().split('\n')
  return head.slice(1).map(row=>{const [id,oid,bytes,p]=row.split('\t');const buf=fs.readFileSync(path.join(base,'sources',p));if(buf.length!==+bytes||sha(buf)!==oid)throw Error('source bytes '+p);const s=buf.toString('utf8');return {id:+id,oid,bytes:+bytes,path:p,source:s,...extract(s)}})
}
function normalize(s){return s.normalize('NFKC').toLowerCase()}
function main(args) {
  const rows=loadAll()
  if(args[0]==='--verify'){
    if(rows.length!==466||new Set(rows.map(d=>d.oid)).size!==465||rows.reduce((n,d)=>n+d.bytes,0)!==3016937)throw Error('corpus counts')
    const r=rows.find(d=>d.path.endsWith('/conditional-poisson-marks.md'));if(r.oid!=='e342fdcc071b376ce7fb7de46fe0d52f93bb8415')throw Error('historical namespace')
    const paths=rows.map(d=>d.path)
    if(new Set(paths).size!==rows.length)throw Error('duplicate path')
    const generated=rows.map(({source,...d})=>JSON.stringify(d)).join('\n')+'\n'
    const stored=fs.readdirSync(path.join(base,'statements')).sort().map(f=>fs.readFileSync(path.join(base,'statements',f),'utf8')).join('')
    if(generated!==stored)throw Error('decisive passage replay')
    console.log(JSON.stringify({files:rows.length,blobs:new Set(rows.map(d=>d.oid)).size,bytes:3016937,passages:rows.reduce((v,r)=>v+r.passages.length,0)}));return
  }
  if(args[0]==='--id'){const r=rows.find(x=>x.id===+args[1]);if(!r)throw Error('unknown id');delete r.source;console.log(JSON.stringify(r,null,2));return}
  if(!args.length){console.error('Usage: node audit.cjs --verify | --id N | TERM [TERM ...]');return}
  const terms=args.map(normalize),hits=rows.map(r=>{const source=normalize(r.source),title=normalize(r.title);if(!terms.every(term=>source.includes(term)||normalize(r.path).includes(term)))return null;return [terms.reduce((v,t)=>v+(title.includes(t)?6:0)+(normalize(r.path).includes(t)?4:0),0),r]}).filter(Boolean).sort((a,b)=>b[0]-a[0]||a[1].id-b[1].id)
  for(const [,r] of hits){console.log([r.id,r.oid,r.path,r.title].join('\t'));for(const [i,l] of r.source.split('\n').entries())if(terms.some(t=>normalize(l).includes(t))){console.log('   '+(i+1)+' '+l.trim().slice(0,180));break}}
}
if(require.main===module)main(process.argv.slice(2))
module.exports={extract}
