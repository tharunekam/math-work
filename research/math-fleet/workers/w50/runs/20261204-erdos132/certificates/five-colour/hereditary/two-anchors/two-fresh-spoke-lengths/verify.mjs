import fs from "node:fs";
import {createHash} from "node:crypto";
import {verify as determinant} from "../fourth-site-resultants/determinants.mjs";
import {verify as dual} from "../genuine-characteristic-zero/signed_bezout.mjs";
import {verify as internal} from "./internal_hits.mjs";
const read=f=>fs.readFileSync(new URL(f,import.meta.url),"utf8"),sha=s=>createHash("sha256").update(s).digest("hex");
const data=JSON.parse(read("receipt.json")),w=read("words.json"),words=JSON.parse(w),all=[...JSON.parse(read("../fourth-site-resultants/fourth-sites.json")).arities,...words.extra_orders];
if(sha(w)!==data.extra_words_sha256||sha(read("../fourth-site-resultants/determinants.mjs"))!==data.determinant_source_sha256||sha(read("../genuine-characteristic-zero/signed_bezout.mjs"))!==data.charzero_source_sha256||sha(read("internal_hits.mjs"))!==data.exact_internal_source_sha256)throw Error("wrong source inputs");
const gcd=(a,b)=>b?gcd(b,a%b):a;
const same=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("exact census mismatch: "+JSON.stringify(a).slice(0,90));};
for(const census of data.all_order_rows.filter(c=>process.argv.length===2||Number(process.argv[2])===c.m)){
 const m=census.m,L=m+(m>>1),a=all.find(x=>x.m===m),multi=words.multiple.find(x=>x.m===m)?.hex.split("."),row=[],extra=[],full=[],rare=new Map;
 if(data.internal_hit_masks[m])same(internal(m),data.internal_hit_masks[m]);
 for(let n=0;n<L*L;n++){
   const v=parseInt(a.hex.slice(2*n,2*n+2),16),p=a.primes[v>>7],t=(v&15)-4,deg=(v>>4)&7;
   const src=[m,Math.floor(n/L),n%L,p,t,deg];full.push(src);
   if(t<0){if(t===-4||multi?.[n])throw Error("unexpected nonterminal");continue;}
   const choice=multi?[...multi[n]].map(x=>parseInt(x,16)):[t];
   if(!choice.length||!choice.includes(t)||new Set(choice).size!==choice.length||choice.some(k=>k<3||k>=m))throw Error("bad witness offsets");
   if(choice.length<=2)rare.set(choice.join(","),choice);
   for(const k of choice){const s=[m,src[1],src[2],p,k,deg];row.push(s);if(k!==t)extra.push(s);}
 }
 same(row.length,census.extra_choices);same([...rare.values()],census.fourth_choices_of_size_one_or_two);
 const masks=[];for(let hole=1;hole<m;hole++){const holes=new Set([0,hole]);let bits=0n;
   for(let i=1;i<m;i++){if(i===hole)continue;
     const survives=Array.from({length:m},(_,d)=>d).filter(d=>gcd(d,m)===1).every(d=>{const hit=k=>holes.has((i+d*k)%m);return hit(1)||hit(2)||[...rare.values()].some(w=>w.every(hit));});
     if(survives)bits|=1n<<BigInt(i);
   }masks.push(bits.toString());}
 same(masks,census.cross_masks);const maximum=Math.max(...masks.map(x=>BigInt(x).toString(2).replace(/0/g,"").length));same(maximum,census.maximum_cross);
 if(2+maximum+census.internal_cap>=m)throw Error("two holes not excluded");
 function verifyGroup(rows,stamp,complete){const dp=rows[0][3];const reports=determinant(m,rows,dp).reports,hashes=[];let tested=0;
    for(let k=0;k<rows.length;k+=12){const block=rows.slice(k,k+12).filter(q=>q[4]>=0);if(!block.length)continue;for(const r of dual(m,block,dp).reports){hashes.push(sha(JSON.stringify(r)));tested+=r.witnesses.length;}}
    same(tested,complete?stamp.dual_checks:stamp.new_label_tests);same(sha(JSON.stringify(reports)),complete?stamp.numerical_determinants_sha256:stamp.numeric_transcript);same(sha(hashes.join("\n")+"\n"),complete?stamp.char_zero_digests_sha256:stamp.signed_transcripts);
 }
 if(extra.length)verifyGroup(extra,data.additional_site_transcripts.find(q=>q.m===m),false);
 if(words.extra_orders.some(q=>q.m===m))verifyGroup(full,data.extra_order_transcripts.find(q=>q.m===m),true);
 console.log("order",m,"geometric fourth-site decisions",row.length*L,"maximum possible cross sites",maximum,"upper bound on covered sites",2+maximum+census.internal_cap);
}
