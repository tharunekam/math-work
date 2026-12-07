import {readdirSync,readFileSync} from "node:fs";
import {join} from "node:path";

function actualOldCap(c,R){const T=BigInt(c.betaTrace),C=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(x=>x.map(BigInt)),lens=c.lens.map(x=>x.join(",")),K=(a,b)=>[a[0]*b[0]+C*a[1]*b[1],a[0]*b[1]+a[1]*b[0]+T*a[1]*b[1]],pts=c.profiles.map(q=>q.p.map(BigInt)),cache=new Map(),allFresh=[];
 function pair(a,b){let key=a<b?a+","+b:b+","+a;if(cache.has(key))return cache.get(key);const u=pts[a].map((x,i)=>x-pts[b][i]),v=u.slice(2),l=K(g[0],K(u,u)),q=K(g[1],K(u,v)),r=K(g[2],K(v,v)),out=[(l[0]+2n*q[0]+r[0])*m,(l[1]+2n*q[1]+r[1])*m].join(",");cache.set(key,out);return out}
 const oldOffset=pts.length;pts.push(...c.old.map(y=>y.map(BigInt)));for(let i=0;i<oldOffset;i++)allFresh[i]=[...new Set(c.old.map((_,j)=>pair(i,oldOffset+j)).filter(v=>!lens.includes(v)))];
 const hist={},phys={},dist={},match={},wit=[];let N=0,lowest=100,lex=Array;
 for(let m=0;m<R.missing_lengths.length;m++){const ids=R.missing_lengths[m].candidates,M=c.missing[m].join(",");for(let i=0;i<ids.length;i++)for(let j=i+1;j<ids.length;j++)for(let k=j+1;k<ids.length;k++)for(let h=k+1;h<ids.length;h++){N++;const z=[ids[i],ids[j],ids[k],ids[h]],cnt=c.lens.map((v,u)=>R.base_old_counts[u]+z.reduce((t,j)=>t+c.profiles[j].old[u],0)),newnew=[];for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){let val=pair(z[a],z[b]),ix=lens.indexOf(val);if(ix>=0)cnt[ix]++;else newnew.push(val)}const max=Math.max(...cnt);hist[max]=(hist[max]||0)+1;if(max<lowest)lowest=max;
 const extra=new Set(newnew);for(let index of z){for(let v of allFresh[index]||[]){extra.add(v)}}
 if(extra.size+c.lens.length<=7){phys[max]=(phys[max]||0)+1;if(!newnew.includes(M)&&new Set(z.map(i=>c.profiles[i].single.find(([id])=>id===m)[1])).size===4){match[max]=(match[max]||0)+1;if(max<=17)wit.push({m,sites:z,counts:cnt})}}

 }}return {id:c.id,N,hist,usable_six:phys,true_matching_six:match,wit};}

const dir=process.argv[2],stars=process.argv[3];
const cases=readdirSync(dir).filter(x=>/^integral-charts-[0-9]+\.jsonl$/.test(x)).sort().flatMap(x=>readFileSync(join(dir,x),"utf8").trim().split("\n").map(JSON.parse));
const recorded=readdirSync(stars).filter(x=>/^nine-star-locations-[0-9]+\.jsonl$/.test(x)).sort().flatMap(x=>readFileSync(join(stars,x),"utf8").trim().split("\n").map(JSON.parse));
if(cases.length!==470||recorded.length!==470)throw Error("expected 470 matching cores");
const profiles=new Map(recorded.map(r=>[r.id,r]));
const results=cases.map(c=>actualOldCap(c,profiles.get(c.id)));
const add=key=>{let h={};for(const r of results)for(const [k,v] of Object.entries(r[key]))h[k]=(h[k]||0)+v;return h};
const output={quartets:results.reduce((a,b)=>a+b.N,0),all:add("hist"),at_most_seven:add("usable_six"),distinguished_matching:add("true_matching_six")};
if(output.quartets!==12863||output.all[15]!==16||Object.keys(output.at_most_seven).some(k=>+k<17)||output.at_most_seven[17]!==49||output.distinguished_matching[17]!==44)throw Error("unexpected lower bound");
console.log(JSON.stringify(output,null,2));
