import fs from "node:fs";import {createHash} from "node:crypto";
import {verify as dual} from "../genuine-characteristic-zero/signed_bezout.mjs";
import {verify as det} from "../fourth-site-resultants/determinants.mjs";
import {verify as internal} from "../two-fresh-spoke-lengths/internal_hits.mjs";
const read=f=>fs.readFileSync(new URL(f,import.meta.url),"utf8"),sha=s=>createHash("sha256").update(s).digest("hex");
const rec=JSON.parse(read("receipt.json")),wt=read("words.json"),words=JSON.parse(wt),base=[...JSON.parse(read("../fourth-site-resultants/fourth-sites.json")).arities,...JSON.parse(read("../two-fresh-spoke-lengths/words.json")).extra_orders];
if(sha(wt)!==rec.words_sha256||sha(read("../fourth-site-resultants/determinants.mjs"))!==rec.source_sha256.determinants||sha(read("../genuine-characteristic-zero/signed_bezout.mjs"))!==rec.source_sha256.basis||sha(read("../two-fresh-spoke-lengths/internal_hits.mjs"))!==rec.source_sha256.internal)throw Error("input bytes changed");
const gcd=(a,b)=>b?gcd(b,a%b):a,same=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("census mismatch");};
for(const table of words.selected.filter(q=>process.argv.length===2||q.m===Number(process.argv[2]))){const m=table.m,L=m+(m>>1),entries=table.rows.split("."),fresh=words.extra_orders.find(x=>x.m===m),bank=fresh??base.find(x=>x.m===m),meta=rec.arity.find(x=>x.m===m),small=new Map,extra=new Map,pos=[],baseline=[];
 const old=internal(m);same(old.max_internal_hits,meta.internal_cap);same(sha(JSON.stringify(old)),meta.old_masks_sha256);same(entries.length,L*L);
 for(let i=0;i<L*L;i++){const v=parseInt(bank.hex.slice(i*2,i*2+2),16),site=(v&15)-4,deg=(v>>4)&7,p=fresh?fresh.prime:bank.primes[v>>7],j=Math.floor(i/L),k=i%L;
  if(site<0){if(site===-4||entries[i])throw Error("unexpected pending anchor");if(fresh)baseline.push([m,j,k,p,site,deg]);continue;}
  const offsets=[...entries[i]].map(x=>parseInt(x,36));if(!offsets.length||offsets.some(x=>x<3||x>=m)||new Set(offsets).size!==offsets.length)throw Error("bad position");if(offsets.length<=4)small.set(offsets.join(","),offsets);
  for(const t of offsets){const r=[m,j,k,p,t,deg];pos.push(r);if(fresh||t!==site){if(!extra.has(p))extra.set(p,[]);extra.get(p).push(r);}}
 }
 if(fresh)det(m,baseline,fresh.prime);same([...small.values()],meta.remaining_offset_shapes);
 const dirs=Array.from({length:m},(_,i)=>i).filter(d=>gcd(d,m)===1);const shifts=Array.from({length:m},(_,i)=>dirs.map(d=>{const at=s=>1n<<BigInt((i+d*s)%m);return {anchors:at(1)|at(2),s:[...small.values()].map(xs=>xs.reduce((q,k)=>q|at(k),0n))};}));let maximum=0,holes=0;
 for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++){holes++;const mask=1n|(1n<<BigInt(a))|(1n<<BigInt(b))|(1n<<BigInt(c));let surviving=0;for(let i=1;i<m;i++)if(!(mask&(1n<<BigInt(i)))&&shifts[i].every(t=>(mask&t.anchors)||t.s.some(s=>(mask&s)===s)))surviving++;maximum=Math.max(maximum,surviving);}
 same(maximum,meta.upper_cross);same(4+maximum+old.max_internal_hits,meta.strict_bound);if(meta.strict_bound>=m)throw Error("inconclusive");
 for(const [p,rows] of extra){const record=rec.extra_signed.find(s=>s.m===m&&s.p===p),matrix=det(m,rows,p).reports,hashes=[];let labels=0;for(let j=0;j<rows.length;j+=10){for(const r of dual(m,rows.slice(j,j+10),p).reports){hashes.push(sha(JSON.stringify(r)));labels+=r.witnesses.length;}}same(sha(JSON.stringify(matrix)),record.determinants_sha256);same(sha(hashes.join("\n")+"\n"),record.signed_sha256);same(labels,record.labels);same(rows.length,record.sites);}
 console.log("order",m,"tested",holes,"four-hole sets and",pos.length*L,"fourth-distance equations; cap",meta.strict_bound);
}
